# The conventions of Koster et al. (1963, Table 83, all 27 products of O and Td with the spinors), Griffith (1962, Table
# C2.1) and Piepho-Schatz (1983, Table C.12.1, Butler's real-O basis) against tables/lf/O_double.json. Standard library only.
#  1. every coupling of the books, in the basis given by the functions of the book, is an intertwiner of LeanFS's irreps,
#     and differs from LeanFS's couplings by a unitary matrix g on the multiplicity (a phase where it is one); the products are
#     complete (sum of the dimensions); tables/lf/conventions_O.json has these matrices;
#  2. the dictionary works: LeanFS's 6-Gamma block of (G3/2)^4 with the gauges put in is the one computed from Koster's
#     couplings in Koster's basis;
#  3. the multiplicity separations: Koster's lines of Gamma4 x Gamma8, Gamma5 x Gamma8 (those of Lean's channels,
#     check_ostar.py) against those of O_double.json (the real form of tools/gen_double.py): rotated with
#     cos^2 = 9/10, 16/25; in Gamma8 x Gamma8 -> Gamma4, Gamma5 cos^2 = 9/10, 0;
#  4. the misprints (ERRATA of tools/gen_conventions.py): the printed values are not an intertwiner, and no phase of the
#     basis vectors cures the two sign errors of Gamma3 x Gamma6 and Gamma3 x Gamma7;
#  (docs/CONVENTIONS.md has the dictionary in words.)
#  5. control: a phase of a whole coupling is not a misprint.
# The transcription of the books' tables is not distributed. Without it (tools/gen_conventions.py SRC, or BOOK_TABLES) the parts
# that read it (the couplings in 1, 4, 5) are left out, and 2, 3 use the couplings rebuilt from the stored bases and gauges; that
# the stored bases are those of the functions of the books is checked in both cases.
# Usage: python3 check_conventions.py
import copy
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_conventions as GC  # noqa: E402
import lftab as L  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


t = GC.load_group()
DIM = {r["label"]: r["dim"] for r in t["irreps"]}
stored = L.load(GC.OUT)
BOOKS = os.path.exists(GC.SRC)
D = GC.read() if BOOKS else {}
if not BOOKS:
    print("     the transcription of the books is not here: their couplings (1), the misprints (4) and 5 are skipped")
RES = {}
for book, S in stored["books"].items():
    irr = {r["label"]: r["_m"] for r in t["irreps"]}
    fun = GC.functions(t["_els"], book)
    W = {x: L.mat(b["W"]) for x, b in S["basis"].items()}
    d = max(L.maxdiff(L.mm(irr[x][g], W[x]), L.mm(W[x], fun[x][g])) for x in W for g in range(len(irr[x])))
    ok = d < 1e-9 and all(L.is_unitary(w) for w in W.values()) and all(L.is_unitary(L.mat(q["g"])) for q in S["gauge"])
    report(f"1. {book}: the stored bases are those of its functions, gauges unitary", ok, f"{len(W)} irreps, {d:.1e}")
    RES[book] = (W, {(q["x"], q["y"], q["z"]): L.mat(q["g"]) for q in S["gauge"]})
for book, data in D.items():
    W, gau, prob, _ = GC.compare(t, book, data)
    RES[book] = (W, {(x, y, z): g for x, y, z, g in gau})
    tot = {}
    for x, y, z, g in gau:
        tot[(x, y)] = tot.get((x, y), 0) + DIM[z] * len(g)
    full = all(v == DIM[x] * DIM[y] for (x, y), v in tot.items())
    report(f"1. {book}: the couplings are intertwiners, gauges unitary", not prob and (full or book != "Koster"),
           f"{len(gau)} couplings of {len(tot)} products" + (str(prob[:3]) if prob else ""))
    S = stored["books"][book]
    d = max([L.maxdiff(L.mat(b["W"]), W[x]) for x, b in S["basis"].items()] +
            [L.maxdiff(L.mat(q["g"]), RES[book][1][(q["x"], q["y"], q["z"])]) for q in S["gauge"]])
    report(f"1. {book}: the stored table", d < 1e-9 and len(S["gauge"]) == len(gau), f"max difference {d:.1e}")

# ---------------------------------------------------------------- 2. the dictionary on a 6-Gamma block
W, G = RES["Koster"]
kos = {}
for x, y, z, cp, T in (GC.tensors("Koster", D["Koster"]) if BOOKS else GC.from_gauges(t, stored["books"]["Koster"])):
    kos.setdefault((x, y, z), []).append((cp, T))
kos = {k: [T for _, T in sorted(v, key=lambda q: q[0])] for k, v in kos.items()}
GG = "G3/2"


def block(cg):
    """F[(e r), (f r')] for ((G G) G) -> G with e x G and G x f: only products that Table 83 has in this order are used:
    L = (B^(GG e)_r (x) 1) ..., with B^(e G d) taken from the table, and R through the exchange of G x f -> f x G"""
    n = DIM[GG]
    es = [z for (x, y, z) in cg if x == GG and y == GG]
    Ls, Rs = [], []
    for e in es:
        for r, B in enumerate(cg[(GG, GG, e)]):
            for s, C in enumerate(cg.get((e, GG, GG), [])):
                de = DIM[e]
                # ((i j) e) k -> l ; and i ((j k) e) -> l with the exchange of i and e
                Ls.append(((e, r, s), [[[[sum(B[i * n + j][a] * C[a * n + k][d] for a in range(de)) for d in range(n)]
                                        for k in range(n)] for j in range(n)] for i in range(n)]))
                Rs.append(((e, r, s), [[[[sum(B[j * n + k][a] * C[a * n + i][d] for a in range(de)) for d in range(n)]
                                        for k in range(n)] for j in range(n)] for i in range(n)]))
    F = {}
    for a, X in Ls:
        for b, Y in Rs:
            F[(a, b)] = sum(complex(X[i][j][k][d]).conjugate() * Y[i][j][k][d]
                            for i in range(n) for j in range(n) for k in range(n) for d in range(n)) / n
    return F


# Table 83 has no Gamma1 x Gamma8: the coupling with A1 is the identity
n = DIM[GG]
one = [[[1 if i == j else 0 for j in range(n)] for i in range(n)]]
kos[("A1", GG, GG)] = one
lf = {k: v for k, v in t["_cg"].items()}
Fk = block({k: v for k, v in kos.items() if k in lf or k[0] == "A1"})
Fl = block({k: lf[k] for k in kos})
g1 = dict(G)
g1[("A1", GG, GG)] = [[L.trace(L.mm(L.dag(lf[("A1", GG, GG)][0]), one[0])) / n]]


def gauge(e, r, s, r0, s0):
    """the coefficient of the LeanFS tree (e, r0, s0) in Koster's tree (e, r, s)"""
    return g1[(GG, GG, e)][r0][r] * g1[(e, GG, GG)][s0][s]


def nc(e):
    return len(lf[(GG, GG, e)]), len(lf[(e, GG, GG)])


dev = 0
for (a, b), v in Fk.items():
    s = 0
    for ra, sa in itertools.product(*map(range, nc(a[0]))):
        for rb, sb in itertools.product(*map(range, nc(b[0]))):
            s += (complex(gauge(*a, ra, sa)).conjugate() * Fl[((a[0], ra, sa), (b[0], rb, sb))] * gauge(*b, rb, sb))
    dev = max(dev, abs(s - v))
plain = max(abs(abs(Fk[k]) - abs(Fl[k])) for k in Fk)
report("2. the recoupling matrix of four Gamma8 of Koster is LeanFS's with the gauges", dev < 1e-9,
       f"{len(Fk)} elements, max difference {dev:.1e}; largest difference of |F| without the gauges {plain:.2f}")

# ---------------------------------------------------------------- 3. multiplicity
for k, c2 in (((x, y, z), c) for (x, y, z), c in {("T1", GG, GG): 0.9, ("T2", GG, GG): 0.64, (GG, GG, "T1"): 0.9,
                                                    (GG, GG, "T2"): 0.0}.items()):
    g = G[k]
    report(f"3. {k[0]} x {k[1]} -> {k[2]}: the angle between the separations", abs(abs(g[0][0]) ** 2 - c2) < 1e-9 and
           abs(abs(g[1][1]) ** 2 - c2) < 1e-9, "g = " + " ".join(f"{complex(v).real:.4f}" for r in g for v in r))

# ---------------------------------------------------------------- 4. the misprints
for book, place, printed, correct, var in GC.ERRATA:
    if not var or not BOOKS:
        continue
    E = copy.deepcopy(D[book])
    for key, rows in var.items():
        for rk, v in rows.items():
            v = [GC.value(q) for q in v.split()]
            if book == "Koster":
                E[key][rk] = v
            else:
                E[key][rk] = (v, E[key][rk][1])
    _, _, prob, _ = GC.compare(t, book, E)
    report(f"4. {book}, {place}: printed values fail", bool(prob), f"{prob[0][3]}" if prob else "")
    if "x Gamma6" in place or "x Gamma7" in place:
        # signs of the four rows (the basis vectors of Gamma8): which make the printed product an intertwiner?
        (key, rows), = var.items()
        good = []
        for sg in itertools.product((1, -1), repeat=4):
            E2 = {key: {rk: [s * c for c in r] for (rk, r), s in zip(E[key].items(), sg)}}
            if not GC.compare(t, book, E2)[2]:
                good.append(sg)
        report(f"4. {place}: only the reversal of the rows +-3/2 against +-1/2 repairs it", sorted(good) ==
               [(-1, 1, 1, -1), (1, -1, -1, 1)], str(good))

# ---------------------------------------------------------------- 5. control
if BOOKS:
    E = copy.deepcopy(D["Koster"])
    for rk in E[("G3", "G6")]:
        E[("G3", "G6")][rk] = [1j * c for c in E[("G3", "G6")][rk]]
    _, g2, prob, _ = GC.compare(t, "Koster", E)
    report("5. control: a phase of a coupling is a gauge, not a misprint", not prob)

print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
