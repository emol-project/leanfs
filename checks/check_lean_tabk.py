# The Lean kernel certificates of the common non-crystallographic molecular groups (v1.8.0): C5v, D5, D5h, D4d,
# their double groups, and the products D5d = D5 x Ci, D5d* (10 tables; LeanFS/TabCertK5.lean, TabCertK8.lean and
# the modules LeanFS/Tab<Name>*.lean written by tools/gen_lean_tabq.py and tools/gen_lean_pent.py), standard
# library only.
#  1. the fields: K5 = Q(sqrt2, sqrt5, sqrt(10 + 2 sqrt5), i) and K8 = Q(sqrt2, sqrt(2 + sqrt2), i) of the generator
#     (a level sqrt r has its radicand r in the level below) multiply associatively and agree with the complex
#     numbers; 4 sin 72 deg = sqrt(10 + 2 sqrt5) and 2 cos 22.5 deg = sqrt(2 + sqrt2);
#  2. the Lean libraries LeanFS/TabCertK5.lean, TabFaithK5, TabChiRowK5, TabSixRowK5, TabPentK5 and the same for
#     K8 are what tools/gen_lean_field.py writes from TabCertQ, TabFaith, ... now (the same definitions and lemmas
#     over the new tower), and LeanFSTables.lean imports them;
#  3. each table is exact in its field (D4d in Q(sqrt2, sqrt3, sqrt5, i); C5v, D5, D5h, C5v*, D5*, D5h*, D5d, D5d*
#     in K5; D4d* in K8): irreps unitary homomorphisms, characters orthonormal, couplings intertwining, isometric
#     and complete, every 6-Gamma block an exact recoupling, unitary, with orthonormal trees, and the pentagon for
#     every quintuple of irreps; a product's couplings are those of its base (lftab.expand_parity);
#  4. the Lean modules are exactly what the generators write from the tables now, in one line after
#     TabC6hStarRep, all imported by LeanFSTables.lean, with no stale module of these names; the coupling of a
#     product is defined as the coupling of its base table;
#  5. controls: C5v is not in Q(sqrt2, sqrt3, sqrt5, i) and D4d* not in K5 (so the new fields are needed); a sign
#     flipped in one 6-Gamma block of D5h fails; a sign flipped in one matrix of an irrep of D5d fails.
# Usage: python3 check_lean_tabk.py
import cmath
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_pent as P  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# 1. the fields
for f, gens in (("K5", [(4, 4 * math.sin(2 * math.pi / 5))]), ("K8", [(2, 2 * math.cos(math.pi / 8))])):
    G.set_field(f)
    random.seed(5)
    n = len(G.RAD)
    bad = 0
    for _ in range(200):
        a, b, c = (G.Q({random.randrange(1 << n): Fr(random.randint(-4, 4), random.choice([1, 2, 3]))
                        for _ in range(3)}) for _ in range(3))
        bad += (a * b) * c != a * (b * c) or a * (b + c) != a * b + a * c
        bad += abs((a * b).cplx() - a.cplx() * b.cplx()) > 1e-9 or abs(a.conj().cplx() - a.cplx().conjugate()) > 1e-9
    m, x = gens[0]
    report(f"field {f}: associative, distributive, agrees with C", bad == 0, f"{G.FIELDS[f]['name']}")
    report(f"field {f}: the top real level is {'4 sin 72' if f == 'K5' else '2 cos 22.5'} deg",
           abs(G.SQ[G.IB // 2] - x) < 1e-12, f"{G.SQ[G.IB // 2]:.13f}")
G.set_field("Q")

# 2. the libraries over K5, K8
out = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "gen_lean_field.py"), "--check"],
                     capture_output=True, text=True, encoding="utf-8")
lib = [ln for ln in out.stdout.splitlines() if ln[:4] in ("ok  ", "DIFF")]
report("LeanFS/Tab*K5, Tab*K8 are the output of tools/gen_lean_field.py", out.returncode == 0 and len(lib) == 10,
       f"{len(lib)} modules" + ("" if out.returncode == 0 else ": " + out.stdout[-300:] + out.stderr[-300:]))
imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")
report("LeanFSTables.lean imports them",
       all(f"import LeanFS.{h}{k}" in imports for k in ("K5", "K8")
           for h in ("TabCert", "TabFaith", "TabChiRow", "TabSixRow", "TabPent")))

# 3., 4. the tables, in one line after TabC6hStarRep: (table, Lean name, base or None, field)
CHAIN = ("TabC6hStarRep", [("D4d", "D4d", None, "Q"), ("C5v", "C5v", None, "K5"), ("D5", "D5", None, "K5"),
                           ("D5h", "D5h", None, "K5"), ("C5v_double", "C5vStar", None, "K5"),
                           ("D5_double", "D5Star", None, "K5"), ("D5h_double", "D5hStar", None, "K5"),
                           ("D5d", "D5d", "D5", "K5"), ("D5d_double", "D5dStar", "D5Star", "K5"),
                           ("D4d_double", "D4dStar", None, "K8")])


def compare(names, tmp, label):
    same = [f for f in names if open(os.path.join(tmp, f), encoding="utf-8").read() == (
        open(os.path.join(LEAN, f), encoding="utf-8").read() if os.path.exists(os.path.join(LEAN, f)) else None)]
    report(f"{label}: the modules are the generators' output", len(same) == len(names),
           f"{len(names)} modules" + ("" if len(same) == len(names) else
                                      ", differ: " + ", ".join(sorted(set(names) - set(same)))))
    report(f"{label}: LeanFSTables.lean imports every module",
           all(f"import LeanFS.{f[:-5]}" in imports for f in names))


def stale(name, names, pent):
    pat = re.compile(rf"^Tab{name}(Data|Rep|Six[0-9a-z]*" + (r"|Pent(Data|[0-9]*)?" if pent else "") + r")\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names)
    report(f"{name}: no stale module", not extra, ", ".join(extra))


def plain(src, g, prev, f):
    G.set_field(f)
    path = os.path.join(ROOT, "tables", "lf", src + ".json")
    try:
        D = G.build(path)
    except G.Fail as e:
        report(f"{g} exact in {G.FIELDS[f]['name']}", False, str(e))
        return prev
    D["src"] = src + ".json"
    report(f"{g} exact in {G.FIELDS[f]['name']}", D["npent"] > 0,
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
           f"{D['npent']} pentagon identities, scale {G.scale_of(D)}")
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, g, tmp, prev)]
        names += [fn for fn, _ in P.emit_pent(D, g, tmp, names[-1][:-5])]
        compare(names, tmp, g)
        stale(g, names, True)
    return names[-1][:-5]


def product(src, name, base, prev, f):
    G.set_field(f)
    path = os.path.join(ROOT, "tables", "lf", src + ".json")
    try:
        D = G.build(path)
        D["src"] = src + ".json"
        G.attach_base(D, base, LEAN, path)
    except G.Fail as e:
        report(f"{name} exact in {G.FIELDS[f]['name']}", False, str(e))
        return prev
    report(f"{name} = {D['base']['src'][:-5]} x Ci exact in {G.FIELDS[f]['name']}", not D["six"],
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings of {base}, scale {D['S']}")
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, name, tmp, prev)]
        compare(names, tmp, name)
        stale(name, names, False)
        data = open(os.path.join(tmp, f"Tab{name}Data.lean"), encoding="utf-8").read()
        refs = re.findall(r"^def c\S+ : MV .* := (\S+)$", data, re.M)
        report(f"{name}: every coupling is a coupling of TabCert{f}.{base}",
               len(refs) == sum(len(v) for v in D["cg"].values()) and
               all(r.startswith(f"TabCert{f}.{base}.c") for r in refs), f"{len(refs)} couplings")
    return names[-1][:-5]


ntab = 0
prev = CHAIN[0]
for src, name, base, f in CHAIN[1]:
    prev = plain(src, name, prev, f) if base is None else product(src, name, base, prev, f)
    ntab += 1
report("tables certified here", ntab == 10, str(ntab))


# 5. controls
def fails(label, path, f):
    G.set_field(f)
    try:
        G.build(path, pentagon_check=False)
        report(label, False, "accepted")
    except (G.Fail, ValueError) as e:
        report(label, True, str(e)[:120])


fails("control: C5v is not in Q(sqrt2, sqrt3, sqrt5, i)", os.path.join(ROOT, "tables", "lf", "C5v.json"), "Q")
fails("control: D4d* is not in K5", os.path.join(ROOT, "tables", "lf", "D4d_double.json"), "K5")


def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


t = json.load(open(os.path.join(ROOT, "tables", "lf", "D5h.json"), encoding="utf-8"))
blk = next(s for s in t["six"] if len(s["F"]) > 1 and any(big(v) for v in s["F"][0]))
j = next(k for k, v in enumerate(blk["F"][0]) if big(v))
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "D5h.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    fails("control: a sign flipped in one 6-Gamma block of D5h fails", p, "K5")

t = json.load(open(os.path.join(ROOT, "tables", "lf", "D5d.json"), encoding="utf-8"))
r = next(r for r in t["irreps"] if r["label"] == "E1u")
M = r["matrices"][1]
k = next(k for k, v in enumerate(M[0]) if big(v))
M[0][k] = [-M[0][k][0], -M[0][k][1]] if isinstance(M[0][k], list) else -M[0][k]
with tempfile.TemporaryDirectory() as tmp:
    with open(os.path.join(tmp, "D5.json"), "w", encoding="utf-8") as fh, \
            open(os.path.join(ROOT, "tables", "lf", "D5.json"), encoding="utf-8") as src:
        fh.write(src.read())
    p = os.path.join(tmp, "D5d.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    fails("control: a sign flipped in one matrix of E1u of D5d fails", p, "K5")

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
