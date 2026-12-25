"""The version of the contract docs/SHELL_ENGINE.md (tables/shell_contract.json, tools/gen_contract.py).
Standard library only.
 1. the list of tables is complete (every table of the kinds of the contract) and every SHA-256 is that of the file;
 2. the document names the same version in its line "Version", and its table of changes has the versions and dates of
    "history"; the last version of "history" is the version;
 3. the field "contract" of shellops_*.json, chain_patterns.json, csfme_*.json names the major version, and the
    shell tables named in csfme_*.json are in the list.
Controls: a changed table, a new table and a table removed are refused by tools/gen_contract.py without a new version.
Usage: python checks/check_contract.py
"""
import copy
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_contract as C  # noqa: E402

FAIL = 0


def check(ok, msg):
    global FAIL
    if not ok:
        FAIL += 1
        print("  FAIL", msg)


def main():
    print("== the version of the contract (docs/SHELL_ENGINE.md)")
    t = json.load(open(C.PATH, encoding="utf-8"))
    now = C.tables()
    old, new = {x["file"]: x for x in t["tables"]}, {x["file"]: x for x in now}
    check(len(old) == len(t["tables"]), "a file listed twice")
    check(set(old) == set(new), f"files listed and present differ: {sorted(set(old) ^ set(new))}")
    for f in sorted(set(old) & set(new)):
        check(old[f] == new[f], f"{f} is not the file of the list")
    doc = open(os.path.join(ROOT, *t["document"].split("/")), encoding="utf-8").read()
    v = re.findall(r"^\*\*Version (\S+)\*\* \((\d{4}-\d\d-\d\d)\)", doc, re.M)
    check(v == [(t["version"], t["history"][-1][1])], f"the version in the document: {v}")
    rows = re.findall(r"^\| (\d+\.\d+) \| (\d{4}-\d\d-\d\d) \|", doc, re.M)
    check(rows == [(h[0], h[1]) for h in t["history"]], f"the table of changes in the document: {rows}")
    check(t["history"][-1][0] == t["version"] == C.VERSION, "the last version of the history")
    major = f"{t['contract']}/{t['version'].split('.')[0]}"
    n = 0
    for f, x in sorted(new.items()):
        if x["kind"] == "group":
            continue
        n += 1
        tab = json.load(open(os.path.join(ROOT, "tables", "lf", f), encoding="utf-8"))
        check(tab.get("contract") == major, f"{f}: contract {tab.get('contract')}")
        if x["kind"] == "csfme":
            check(all(s["table"] in new for s in tab["shells"]) and tab["table"] in new, f"{f}: tables not listed")
    print(f"  {t['contract']} {t['version']}: {len(now)} tables, {n} of them with the field \"contract\"")
    # controls
    a, b, c = copy.deepcopy(t), copy.deepcopy(t), copy.deepcopy(t)
    a["tables"][0]["sha256"] = "0" * 64
    b["tables"].append({"file": "new.json", "kind": "csfme", "sha256": "0" * 64})
    del c["tables"][0]
    c["version"] = t["version"].split(".")[0] + ".999"
    for name, x in (("a changed table", a), ("a new table", b), ("a table removed in a minor version", c)):
        why = C.refusal(t, x)
        check(bool(why), f"control, {name}: accepted")
        print(f"  control, {name}: {'refused, as it must' if why else 'accepted (wrong)'}")
    check(C.refusal(t, t) == "", "the same list is accepted")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
