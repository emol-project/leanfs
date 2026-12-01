"""Replace each `simp? [...]` in a Lean file by the `simp only [...]` that Lean suggested (from a saved log)."""
import re
import sys

src, log = sys.argv[1], sys.argv[2]
lines = open(src, encoding="utf-8").read().split("\n")
out = open(log, encoding="utf-8").read().split("\n")

import json
sugg = {}
for raw in out:
    raw = raw.strip()
    if not raw.startswith("{"):
        continue
    msg = json.loads(raw)
    d = msg.get("data", "")
    if not d.startswith("Try this:"):
        continue
    s = " ".join(x.strip() for x in d[len("Try this:"):].split("\n")).strip().replace("[apply] ", "")
    key = (msg["pos"]["line"], msg["pos"]["column"])
    if key in sugg and sugg[key] != s:
        print("conflicting suggestions at", key)
    sugg[key] = s

def wrap(prefix, s, ind, width=118):
    toks = s.split(" ")
    res, line = [], prefix
    for t in toks:
        if len(line) + len(t) + 1 > width and line.strip():
            res.append(line)
            line = ind + t
        else:
            line = line + t if line.endswith(" ") or line == "" else line + " " + t
    res.append(line)
    return res


# process from the bottom so line numbers stay valid
for (ln, col) in sorted(sugg, reverse=True):
    s = sugg[(ln, col)]
    li = ln - 1
    text = lines[li]
    assert text[col:].startswith("simp?"), (ln, col, text)
    # find the end of the simp? call: the matching ']' (possibly on later lines)
    depth, j, k = 0, li, col
    started = False
    while True:
        t = lines[j]
        while k < len(t):
            if t[k] == "[":
                depth += 1
                started = True
            elif t[k] == "]":
                depth -= 1
                if started and depth == 0:
                    break
            k += 1
        if started and depth == 0 and k < len(t):
            break
        j += 1
        k = 0
    rest = lines[j][k + 1:]
    prefix = text[:col]
    ind = " " * (len(prefix) - len(prefix.lstrip()) + 2)
    new = wrap(prefix, s + rest, ind)
    lines[li:j + 1] = new

open(src, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print(len(sugg), "suggestions applied")
