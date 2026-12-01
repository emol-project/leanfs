"""Remove the simp arguments that Lean reports as unused (from a --json log)."""
import json
import sys

src, log = sys.argv[1], sys.argv[2]
lines = open(src, encoding="utf-8").read().split("\n")
hits = []
for raw in open(log, encoding="utf-8"):
    raw = raw.strip()
    if not raw.startswith("{"):
        continue
    m = json.loads(raw)
    d = m.get("data", "")
    if d.startswith("This simp argument is unused:"):
        name = d.split("\n")[1].strip()
        hits.append((m["pos"]["line"], m["pos"]["column"], name))
for ln, col, name in sorted(set(hits), reverse=True):
    t = lines[ln - 1]
    assert t[col:col + len(name)] == name, (ln, col, name, t)
    after = t[col + len(name):]
    if after.startswith(", "):
        t = t[:col] + after[2:]
    elif after.startswith(","):
        t = t[:col] + after[1:].lstrip()
    else:
        # last on its line (before ']' or end of line): remove the preceding ", "
        before = t[:col].rstrip()
        if before.endswith(","):
            t = before[:-1] + after
        elif before.endswith("[") :
            t = t[:col] + after
        else:
            # previous line ends with ','
            t = t[:col] + after
            lines[ln - 2] = lines[ln - 2].rstrip().rstrip(",")
    lines[ln - 1] = t if t.strip() else None
# drop lines that became blank inside a simp list
lines = [l for l in lines if l is not None]
open(src, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print(len(set(hits)), "unused arguments removed")
