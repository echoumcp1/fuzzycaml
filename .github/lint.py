#!/usr/bin/env python3
"""Runs merlint, zanuda and dead_code_analyzer, and prints their findings.

The exit status is 1 if there is a finding, or if a linter did not check every source file.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

MEASURED = {"E005": "has {} lines", "E001": "has a cyclomatic complexity of {}"}
ZANUDA = {
    "use_match_instead_of_equality": "compares a list, an option or a bool with = in an if. Use match",
    "wrong_ignoring": "calls ignore without the type of the argument",
    "forbid_many_nested_if_expressions": "has more than three nested ifs",
}
DEAD_CODE = {
    "UNUSED EXPORTED VALUES": ("unused_value", "is never used"),
    "OPTIONAL ARGUMENTS: ALWAYS": ("always_passed", "is passed in every call, so it need not be optional"),
    "OPTIONAL ARGUMENTS: NEVER": ("never_passed", "is never passed"),
}
# These two have no limit for the length, because they are only lists of names.
NO_LENGTH_LIMIT = {("lib/generator/config.ml", "all_features"), ("lib/generator/config.ml", "all_forms")}
MESSAGES = {**MEASURED, **ZANUDA, **dict(DEAD_CODE.values())}
DEFINITION = re.compile(
    r"(?:let|and|module|type|external)\b(?:\[@[^]]*\]|%\w+)?(?: rec| type| nonrec)?"
    r"(?: '\w+| \('[^)]*\))? +([\w']+|\(.*?\))"
)
QUOTED_STRING = re.compile(r"\{(?:%+[\w.]+ *)?(\w*)\|.*?\|\1\}", re.DOTALL)


def stop(message):
    sys.exit(f"lint.py: {message}")


def run(*command, accepted=(0,)):
    result = subprocess.run(command, capture_output=True, text=True, errors="replace")
    if result.returncode not in accepted:
        stop(f"{command[0]} failed with exit status {result.returncode}:\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result


def require_all(linter, checked, expected):
    missing = sorted(set(expected) - set(checked))
    if missing:
        stop(f"{linter} did not check {', '.join(missing)}")


def enclosing_definition(path, line):
    """The top-level definition around a line. In formatted code only these start in the first column."""
    source = QUOTED_STRING.sub(lambda string: "\n" * string[0].count("\n"), Path(path).read_text())
    for text in reversed(source.split("\n")[:line]):
        if match := DEFINITION.match(text):
            return match[1]
    return "(start of the file)"


def merlint(sources):
    result = run("merlint", "--rules", "+".join(MEASURED), "--json", accepted=(0, 1, 2, 3))
    report = json.loads(result.stdout)
    for problem in ["build_failure", "unchecked_files", "unclaimed_files", "unbuilt_files", "skipped_paths", "failed_checks", "excluded"]:
        if report[problem]:
            stop(f"merlint did not check everything. {problem}: {report[problem]}")
    if report["files_analyzed"] != len(sources):
        stop(f"merlint checked {report['files_analyzed']} files instead of {len(sources)}")
    # merlint does not apply these rules to tests, and it takes every file with such a path for one.
    for path in sources:
        if not path.startswith("test/") and re.search(r"(^|/)(tests?/|test(_[^/]*)?\.[^/]*$)", path, re.IGNORECASE):
            stop(f"merlint takes {path} for a test and does not check its functions. Rename the file or its folder")
    for issue in report["issues"]:
        name, number = re.match(r"Function '(.*)' (?:is|has cyclomatic complexity of) (\d+)", issue["message"]).groups()
        path = issue["location"]["file"]
        if issue["code"] != "E005" or (path, name) not in NO_LENGTH_LIMIT:
            yield path, issue["location"]["start"]["line"], name, issue["code"], number


def zanuda(sources):
    with tempfile.TemporaryDirectory() as folder:
        lints, output = f"{folder}/lints.json", f"{folder}/findings.jsonl"
        run("zanuda", "-dump-lints", lints)
        known = {lint["id"] for lint in json.loads(Path(lints).read_text())}
        require_all("zanuda", known, ZANUDA)
        # zanuda prints only one finding for each place, so a finding of another rule could hide one of these.
        others = [f"-no-{lint}" for lint in known - set(ZANUDA) - {"lint_filesystem"}]
        result = run("zanuda", "-dir", ".", "-v", "-no-check-filesystem", *others, "-ordjsonl", output)
        report = [json.loads(line) for line in Path(output).read_text().splitlines() if line]
    checked = re.findall(r"^process_cmt_typedtree cmt: _build/default/(.*)$", result.stdout, re.MULTILINE)
    # An interface has no expressions, so these rules find nothing in it.
    require_all("zanuda", checked, [path for path in sources if path.endswith(".ml")])
    for finding in report:
        path, line = finding["location"]["path"], finding["location"]["range"]["start"]["line"]
        yield path, line, enclosing_definition(path, line), finding["code"]["value"], None


def dead_code_analyzer(sources):
    result = run("dead_code_analyzer", "--nothing", "-E", "all", "-Oa", "all", "-On", "all", "--verbose", "_build/default")
    if errors := re.findall(r"^(?:ERROR|Warning|\*\*\* WARNING).*", result.stderr, re.MULTILINE):
        stop("dead_code_analyzer: " + "\n".join(errors))
    # lib/.fuzzycaml_lib.objs/byte/fuzzycaml_lib__Text.cmt is the module Text, in lib or a folder below it.
    units = re.findall(r"^Scanning .* from _build/default/(.*?)\.[^/]*/.*/(.*)\.cmti?$", result.stderr, re.MULTILINE)
    modules = {(folder, unit.split("__")[-1].lower()) for folder, unit in units}
    checked = [path for path in sources for folder, module in modules if path.startswith(folder) and Path(path).stem.lower() == module]
    require_all("dead_code_analyzer", checked, sources)
    sections = dict(re.findall(r"^\.> ([^\n]*):\n=+\n(.*?)^-+$", result.stdout, re.MULTILINE | re.DOTALL))
    if set(sections) != set(DEAD_CODE):
        stop(f"dead_code_analyzer printed the sections {sorted(sections)} instead of {sorted(DEAD_CODE)}")
    for section, (rule, _) in DEAD_CODE.items():
        for text in sections[section].splitlines():
            if text in ("", "Nothing else to report in this section"):
                continue
            match = re.fullmatch(r"/workspace_root/(.*?):(\d+): (\S+)", text)
            if not match:
                stop(f"cannot read this line of dead_code_analyzer: {text}")
            path, line, name = match[1], int(match[2]), match[3]
            # Dune generates the other files.
            if path in sources:
                if name.startswith("?"):
                    name = f"{enclosing_definition(path, line)} {name}"
                yield path, line, name, rule, None


def main():
    if not shutil.which("dune"):
        stop("dune is not in PATH. Activate the opam switch")
    for tool in ["merlint", "zanuda", "dead_code_analyzer"]:
        if not shutil.which(tool):
            stop(f"{tool} is not in PATH. Run .github/install-linters.sh in an opam switch with OCaml 5.5.2")
    files = run("git", "ls-files", "--cached", "--others", "--exclude-standard", "*.ml", "*.mli").stdout.splitlines()
    sources = [path for path in files if Path(path).exists()]
    run("dune", "build", "@check")
    findings = [finding for linter in [merlint, zanuda, dead_code_analyzer] for finding in linter(sources)]
    for path, line, name, rule, number in sorted(findings, key=lambda finding: finding[:4]):
        print(f"{path}:{line}: {name} {MESSAGES[rule].format(number)} [{rule}]")
    totals = Counter(rule for _, _, _, rule, _ in findings)
    for rule in MESSAGES:
        print(f"{totals[rule]:4} {rule}")
    print(f"{len(sources)} files checked, {len(findings)} findings")
    sys.exit(1 if findings else 0)


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent.parent)
    main()
