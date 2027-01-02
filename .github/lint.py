#!/usr/bin/env python3
"""lint.py [--update]

Runs merlint, zanuda and dead_code_analyzer, and compares their findings with
lint-exceptions.txt. The exit status is 1 if a finding is new or worse than in that file, or if
a linter did not check every source file. --update writes the findings of this run to the file.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXCEPTIONS = HERE / "lint-exceptions.txt"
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
# These functions have no limit for the length, because they are only lists of forms or features.
NO_LENGTH_LIMIT = {
    ("lib/generator/config.ml", "all_features"),
    ("lib/generator/config.ml", "all_forms"),
    ("lib/generator/generic.ml", "generic"),
}
MESSAGES = {**MEASURED, **ZANUDA, **dict(DEAD_CODE.values())}
DEFINITION = re.compile(
    r"(?:let|and|module|type|external)\b(?:\[@[^]]*\]|%\w+)?(?: rec| type| nonrec)?"
    r"(?: '\w+| \('[^)]*\))? +([\w']+|\(.*?\))"
)
QUOTED_STRING = re.compile(r"\{(?:%+[\w.]+ *)?(\w*)\|.*?\|\1\}", re.DOTALL)
HEADER = """\
# Findings of the linters that CI accepts: rule, file, function and number. For E005 the number is
# the length in lines, for E001 the complexity, and for other rules how often the finding occurs.
# .github/lint.py --update writes this file.
"""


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


class Findings:
    def __init__(self):
        self.numbers, self.lines = defaultdict(int), defaultdict(list)

    def measured(self, rule, path, name, line, number):
        # Functions in different modules of a file can have the same name.
        key, copy = (rule, path, name), 1
        while key in self.numbers:
            copy += 1
            key = (rule, path, f"{name}({copy})")
        self.numbers[key] = number
        self.lines[key].append(line)

    def counted(self, rule, path, name, line):
        self.numbers[rule, path, name] += 1
        self.lines[rule, path, name].append(line)


def merlint(sources, findings):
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
    # merlint sorts by length, but the number of a copy in measured() must be its place in the file.
    for issue in sorted(report["issues"], key=lambda issue: issue["location"]["start"]["line"]):
        name, number = re.match(r"Function '(.*)' (?:is|has cyclomatic complexity of) (\d+)", issue["message"]).groups()
        location = issue["location"]
        if issue["code"] == "E005" and (location["file"], name) in NO_LENGTH_LIMIT:
            continue
        findings.measured(issue["code"], location["file"], name, location["start"]["line"], int(number))


def zanuda(sources, findings):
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
        findings.counted(finding["code"]["value"], path, enclosing_definition(path, line), line)


def dead_code_analyzer(sources, findings):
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
                findings.counted(rule, path, name, line)


def read_exceptions():
    numbers = {}
    for line in EXCEPTIONS.read_text().splitlines():
        if line and not line.startswith("#"):
            rule, path, rest = line.split(" ", 2)
            name, number = rest.rsplit(" ", 1)
            numbers[rule, path, name] = int(number)
    return numbers


def main():
    arguments = sys.argv[1:]
    if arguments not in ([], ["--update"]):
        stop(__doc__)
    if not shutil.which("dune"):
        stop("dune is not in PATH. Activate the opam switch")
    for tool in ["merlint", "zanuda", "dead_code_analyzer"]:
        if not shutil.which(tool):
            stop(f"{tool} is not in PATH. Run .github/install-linters.sh in an opam switch with OCaml 5.5.2")
    files = run("git", "ls-files", "--cached", "--others", "--exclude-standard", "*.ml", "*.mli").stdout.splitlines()
    sources = [path for path in files if Path(path).exists()]
    run("dune", "build", "@check")
    findings = Findings()
    for linter in [merlint, zanuda, dead_code_analyzer]:
        linter(sources, findings)
    found = findings.numbers

    if arguments:
        lines = [f"{' '.join(key)} {number}\n" for key, number in sorted(found.items())]
        EXCEPTIONS.write_text(HEADER + "".join(lines))
        print(f"wrote {len(lines)} findings to {EXCEPTIONS.relative_to(Path.cwd())}")
        return

    accepted = read_exceptions()
    worse = [key for key in sorted(found) if found[key] > accepted.get(key, 0)]
    for key in worse:
        rule, path, name = key
        message = MESSAGES[rule].format(found[key])
        if key in accepted:
            message += f" ({accepted[key]} in lint-exceptions.txt, now {found[key]})"
        for line in sorted(set(findings.lines[key])):
            print(f"{path}:{line}: {name} {message} [{rule}]")
    better = [key for key in sorted(accepted) if found.get(key, 0) < accepted[key]]
    for key in better:
        print(f"better than in lint-exceptions.txt: {' '.join(key)}, {accepted[key]} -> {found.get(key, 0)}")
    if better:
        print("Update the file with .github/lint.py --update")
    print(f"{len(sources)} files checked, {len(worse)} findings that are new or worse")
    if worse:
        print("Fix them, or accept them with .github/lint.py --update and commit lint-exceptions.txt")
    sys.exit(1 if worse else 0)


if __name__ == "__main__":
    os.chdir(HERE.parent)
    main()
