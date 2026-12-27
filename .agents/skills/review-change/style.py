"""style.py [REPO] [BASE]: names and comments that a change adds. Exit status 1 if there are any to look at."""
import re
import subprocess
import sys

repo = sys.argv[1] if len(sys.argv) > 1 else "."
base = sys.argv[2] if len(sys.argv) > 2 else "HEAD"
diff = subprocess.run(["git", "-C", repo, "diff", "-U0", base, "--", "*.ml", "*.mli"], check=True, stdout=subprocess.PIPE, text=True).stdout

BINDING = re.compile(r"\b(?:let|and)(?:\[@[^\]]*\])?\s+(?:rec\s+)?([a-z]\w*'*)((?:\s+[~?]?\(?[a-z]\w*'*(?:\s*:[^)=]*\))?)*)\s*(?::[^=]*)?=")
FUNCTION = re.compile(r"\bfun\s+((?:[~?]?\(?[a-z_]\w*'*(?:\s*:[^)]*\))?\s*)+)->")
VAGUE = {"tmp", "temp", "foo", "bar", "data", "stuff", "thing", "obj", "res", "ret", "val", "aux", "helper", "do_it", "process", "handle"}


def strip(line):
    line = re.sub(r"\{\|.*?\|\}", '""', line)
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', line)


def names(line):
    found = []
    for match in BINDING.finditer(line):
        found += [match[1], *re.findall(r"[a-z]\w*'*", re.sub(r":[^)]*", "", match[2]))]
    for match in FUNCTION.finditer(line):
        found += re.findall(r"[a-z]\w*'*", re.sub(r":[^)]*", "", match[1]))
    return found


path, number, added, comment_lines, open_comment, findings = "", 0, 0, 0, False, []
for line in diff.splitlines():
    if line.startswith("+++ "):
        path, open_comment = line[6:], False
    elif line.startswith("@@"):
        number, open_comment = int(re.search(r"\+(\d+)", line)[1]) - 1, False
    elif line.startswith("+"):
        number += 1
        added += 1
        text = strip(line[1:])
        if open_comment or "(*" in text:
            comment_lines += 1
            if not open_comment:
                findings.append(f"{path}:{number}: comment: {line[1:].strip()[:100]}")
            open_comment = text.rfind("(*") > text.rfind("*)") or (open_comment and "*)" not in text)
            continue
        for name in names(text):
            if len(name.rstrip("'")) == 1:
                findings.append(f"{path}:{number}: one-letter name `{name}`: {line[1:].strip()[:80]}")
            elif name in VAGUE or re.fullmatch(r"[a-z]\d+", name):
                findings.append(f"{path}:{number}: vague name `{name}`: {line[1:].strip()[:80]}")

print("\n".join(findings))
print(f"{added} lines added, {comment_lines} of them comments, {len(findings)} places to look at")
sys.exit(1 if findings else 0)
