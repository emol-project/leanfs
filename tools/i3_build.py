"""Assemble LeanFS/IStarBranch.lean from i3_out.txt (ab12 lemmas + T2 certificate) and the template i3_tmpl.lean.
Usage: python tools/i3_build.py <output> (after i3_gen.py, in the same directory)."""
import os
import sys

out = open("i3_out.txt", encoding="utf-8").read().split("\n")
lc = [l for l in out if l.startswith("LC: ")][0][4:]
ab_lines = [l for l in out if l and not l.startswith("LC: ")]


def wrap(s, first_ind, ind, width=120):
    words = s.split(" ")
    lines, cur = [], first_ind
    for w in words:
        if len(cur) + len(w) + (0 if cur.strip() == "" else 1) > width:
            lines.append(cur.rstrip())
            cur = ind + w
        else:
            cur = cur + ("" if cur.strip() == "" else " ") + w
    lines.append(cur.rstrip())
    return "\n".join(lines)


ab_out = []
for l in ab_lines:
    if len(l) <= 120:
        ab_out.append(l)
    else:
        ind = "  " if l.startswith("  ") else ""
        ab_out.append(wrap(l.strip(), ind, ind + "  "))
ab_txt = "\n".join(ab_out)

# S5 certificate: c * x0^p x1^q * (eps^(3p+12q) - 1) = c * mon * geom(eps^5) * (eps^5 - 1)
f12 = [((11, 1), 1), ((6, 6), 11), ((1, 11), -1)]
terms = []
for (p, q), c in f12:
    e = 3 * p + 12 * q
    assert e % 5 == 0
    g = " + ".join(f"ε ^ {5 * k}" for k in range(e // 5 - 1, 0, -1)) + " + 1"
    mon = f"x 0 ^ {p} * x 1" if q == 1 else (f"x 0 * x 1 ^ {q}" if p == 1 else f"x 0 ^ {p} * x 1 ^ {q}")
    cs = "" if c == 1 else ("-" if c == -1 else f"{c} * ")
    terms.append(f"{cs}{mon} * ({g}) * eps5")
s5c = " + ".join(terms).replace("+ -", "- ")

tmpl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "i3_tmpl.lean"), encoding="utf-8").read()
txt = tmpl.replace("@AB12@", ab_txt)
txt = txt.replace("@S5C@", wrap("linear_combination " + s5c, "  ", "    "))
txt = txt.replace("@T2C@", wrap("linear_combination " + lc, "  ", "    "))
dst = sys.argv[1]
open(dst, "w", encoding="utf-8", newline="\n").write(txt)
bad = [i + 1 for i, l in enumerate(txt.split("\n")) if len(l) > 120]
print("written", len(txt.split("\n")), "lines; long:", bad)
