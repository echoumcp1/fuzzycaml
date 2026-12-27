"""check.py DRAFT_FOLDER: compare a draft report with the template in SKILL.md"""
import re
import sys
from pathlib import Path

folder = Path(sys.argv[1])
template = re.search(r"````markdown\n(.*?)````", (Path(__file__).parent / "SKILL.md").read_text(), re.S)[1].strip()
problems = []
missing = [name for name in ("issue.md", "prog.ml") if not (folder / name).exists()]
if missing:
    raise SystemExit(f"missing in {folder}: {', '.join(missing)}")
issue = (folder / "issue.md").read_text().strip()
last_line = template.splitlines()[-1]
before_model, after_model = last_line.split(" assisted by <model>")
if not re.fullmatch(re.escape(before_model) + r"( assisted by [^.]\S.*?)?" + re.escape(after_model), issue.splitlines()[-1]):
    problems.append(f"the last line must be: {last_line}")
for heading in re.findall(r"^## .*$", template, re.M):
    if heading not in issue:
        problems.append(f"missing heading: {heading}")
program = re.search(r"```ocaml\n(.*?)```", issue, re.S)
if not program or program[1].strip() != (folder / "prog.ml").read_text().strip():
    problems.append("the program in issue.md is not the same as prog.ml")
print("\n".join(problems) or "ok")
sys.exit(bool(problems))
