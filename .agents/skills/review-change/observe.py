"""observe.py FOLDER [N]: read Hegel's records of a shrinking test and show what is left, and where the choices come from.

Make the records with:
  HEGEL_OBSERVABILITY=FOLDER HEGEL_OBSERVABILITY_PHASES=generate,target,shrink HEGEL_EXPERIMENTAL_OBSERVABILITY_CHOICES=1 <fuzzer> ...
"""
import collections
import glob
import json
import sys

folder = sys.argv[1]
shown = int(sys.argv[2]) if len(sys.argv) > 2 else 25
records = [json.loads(line) for path in sorted(glob.glob(f"{folder}/*testcases*.jsonl")) for line in open(path)]
if not records:
    raise SystemExit(f"no records in {folder}")


def names(record):
    note = next((str(n) for n in record["metadata"]["notes"] if "choices: " in str(n)), "")
    return note.partition("choices: ")[2].replace("Fuzzycaml_lib__", "").split()


def simplest(node):
    limits = node.get("constraints") or {}
    if node["type"] == "boolean":
        return not node["value"]
    if node["type"] == "integer":
        low, high = limits.get("min_value"), limits.get("max_value")
        toward = limits.get("shrink_towards") or 0
        toward = max(low, toward) if low is not None else toward
        return node["value"] == (min(high, toward) if high is not None else toward)
    return node["value"] in (0, 0.0, "", None)


phases = collections.defaultdict(collections.Counter)
for record in records:
    phases[record["metadata"].get("phase")][record["status"]] += 1
for phase, results in phases.items():
    print(f"{phase}: {sum(results.values())} programs, {dict(results)}")

failing = [r for r in records if r["status"] == "failed" and r["metadata"].get("choice_nodes")]
if not failing:
    raise SystemExit("no failing program in the records")
sizes = [len(r["metadata"]["choice_nodes"]) for r in failing]
print(f"choices in the failing programs: first {sizes[0]}, smallest {min(sizes)}, last {sizes[-1]}")
best = min(failing, key=lambda r: len(r["metadata"]["choice_nodes"]))
nodes, places = best["metadata"]["choice_nodes"], names(best)
if len(places) != len(nodes):
    print(f"warning: {len(places)} names for {len(nodes)} choices, so the names can be wrong")
    places = (places + ["?"] * len(nodes))[: len(nodes)]
features = [i for i, p in enumerate(places) if ".start_program" in p]
rest = [i for i in range(len(nodes)) if i not in set(features)]
print(f"smallest program: {len(rest)} choices without the feature switches, {sum(not simplest(nodes[i]) and not nodes[i]['was_forced'] for i in rest)} of them not at their simplest value")
print("\nnot simplest (choice number, value, place):")
for i in [i for i in rest if not simplest(nodes[i]) and not nodes[i]["was_forced"]][:shown]:
    print(f"  {i:5} {str(nodes[i]['value'])[:20]:>20}  {places[i]}")
print("\nplaces with the most choices left:")
for place, count in collections.Counter(places[i] for i in rest).most_common(shown):
    print(f"  {count:5}  {place}")
