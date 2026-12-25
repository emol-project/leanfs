# The certified group tables as a Sys (LeanFS/TabSys<G>.lean, written by tools/gen_lean_tabsys.py; hexpr R19 (c)),
# standard library only.
#  1. The Lean modules TabSys<G>.lean of the groups of the generator are exactly what it writes now, and all are
#     imported by LeanFSTables.lean.
#  2. What the generator reads from the certificates (order, dimensions, channels) agrees with tables/lf/<G>.json:
#     the order, the dimensions of the irreps, and the channels x (x) y -> z are those of the couplings of the table
#     (for a product with the inversion, those of the group without it with the parities), each with multiplicity one.
#  3. Controls: a group with couplings of multiplicity two (I) and a group with complex irreps (C3) are refused.
#  4. The groups with multiplicity (I, Ih; LeanFS/TabSys<G>Tab.lean, TabSys<G>Burn<k>.lean, TabSys<G>.lean): the
#     modules are what the generator writes, all imported; order, dimensions, channels and the number of copies of
#     each agree with the table; every copy of the certificate is the coupling of the table times a scale lambda
#     (up to sign) with lambda^2 = nu / s^2, nu the norm the module states (so the MSys of Lean has the couplings of
#     the table, normalized by sqrt(nu)); the witness nu * nw = nN != 0 holds; control: a group without
#     multiplicity (C3v) is refused by this mode.
#  5. The double groups with time reversal (R30 step 2; LeanFS/TabSys<G>StarTab.lean, ...Burn<k>, TabSys<G>Star.lean):
#     the modules are what the generator writes, all imported; order, dimensions, channels and copies agree with
#     tables/lf/<G>_double.json; every copy is the coupling of the table times lambda, |lambda|^2 = nu / s^2; the
#     witnesses hold; the time-reversal matrices of the modules are those of the table (times s); in floating point,
#     A r(g)^* = r(g) A, (A A^*)^2 = 1, and every coupling B of the table satisfies (A_x (x) A_y) B^* = B A_z and
#     B^H (A_x (x) A_y) = A_z B^T (the form the Lean checks); control: a double group with a complex pair (C3v*) is
#     refused.
#  6. The groups with complex pairs (R30 step 2; LeanFS/TabSys<G>Tab.lean, ...Burn<k>, TabSys<G>.lean, <G> single or
#     <G>Star): the modules are what the generator writes, all imported; order, dimensions, channels and copies
#     agree with the tables; every copy is the coupling of the table times lambda, |lambda|^2 = nu / s^2; the
#     witnesses hold; the pairing is the partner of the table (or the irrep itself); in floating point the
#     time-reversal matrices are unitary and b r(sigma x, g)^* = r(x, g) b; controls: a group with real irreps (C3v)
#     and a double group with time reversal on every irrep (C2v*) are refused by this mode.
# Usage: python3 check_lean_tabsys.py
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabsys as G  # noqa: E402

FAIL = []


def ok(name, cond, extra=""):
    print("%s: %s%s" % (name, "ok" if cond else "FAIL", ("  " + extra) if extra else ""))
    if not cond:
        FAIL.append(name)


with open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8") as f:
    top = f.read()

fresh = []
for g in G.GROUPS:
    with open(os.path.join(LEAN, "TabSys%s.lean" % g), encoding="utf-8") as f:
        fresh.append(f.read() == G.module(g) and ("import LeanFS.TabSys%s\n" % g) in top)
ok("1. the %d modules are what the generator writes, all imported" % len(G.GROUPS), all(fresh))
MODS_M = {}
for g in G.GROUPS_M:
    MODS_M.update(G.modules_m(g))
other = sorted(n for n in os.listdir(LEAN) if n.startswith("TabSys") and n.endswith(".lean")
               and n[6:-5] not in G.GROUPS + ["", "Q", "Spin", "Time", "TimeQ"] and n[:-5] not in MODS_M)
MODS_T = {}
for g in G.GROUPS_T:
    MODS_T.update(G.modules_t(g))
MODS_C = {}
for g in G.GROUPS_C:
    MODS_C.update(G.modules_c(g))
other = [n for n in other if n[:-5] not in MODS_T and n[:-5] not in MODS_C and n[6:-5] not in ["Cx", "CxQ"]]
ok("   no other module TabSys<G>.lean", not other, " ".join(other))


def table(g):
    with open(os.path.join(ROOT, "tables", "lf", "%s.json" % g), encoding="utf-8") as f:
        return json.load(f)


def channels(g):
    """The channels (x, y, z) of a table; for a product with the inversion (`parity_product_of`), from those of the
    group without it: `x_p (x) y_q -> z_(pq)`, the label of `x_p` being the label of `x` with `g` or `u` added."""
    t = table(g)
    labels = [i["label"] for i in t["irreps"]]
    base = t["group"].get("parity_product_of")
    if not base:
        return [(labels.index(c["x"]), labels.index(c["y"]), labels.index(c["z"])) for c in t["couplings"]]
    out = []
    for (x, y, z) in channels(base):
        bl = [i["label"] for i in table(base)["irreps"]]
        for p in "gu":
            for q in "gu":
                r = "g" if p == q else "u"
                out.append((labels.index(bl[x] + p), labels.index(bl[y] + q), labels.index(bl[z] + r)))
    return out


agree = []
for g in G.GROUPS:
    I = G.info(g)
    with open(os.path.join(ROOT, "tables", "lf", "%s.json" % g), encoding="utf-8") as f:
        t = json.load(f)
    dims = [i["dim"] for i in t["irreps"]]
    ch = sorted(channels(g))
    mult = all(c.get("mult", 1) == 1 for c in table(g)["couplings"])
    if t["group"].get("parity_product_of"):
        mult = mult and all(c.get("mult", 1) == 1 for c in table(t["group"]["parity_product_of"])["couplings"])
    agree.append(t["group"]["order"] == I["n_el"] and dims == I["d"] and ch == sorted(I["cg"]) and mult)
ok("2. order, dimensions and channels agree with the tables, multiplicity one", all(agree),
   "%d groups, %d channels" % (len(G.GROUPS), sum(len(G.info(g)["cg"]) for g in G.GROUPS)))


def refused(g):
    try:
        G.info(g)
    except SystemExit as e:
        return str(e)
    return ""


r1, r2 = refused("I"), refused("C3")
ok("3. control: I is refused (multiplicity)", "multiplicity" in r1, r1)
ok("   control: C3 is refused (complex irreps)", "real" in r2, r2)

fresh = []
for name, text in MODS_M.items():
    with open(os.path.join(LEAN, name + ".lean"), encoding="utf-8") as f:
        fresh.append(f.read() == text and ("import LeanFS.%s\n" % name) in top)
ok("4. the %d modules of %s are what the generator writes, all imported" % (len(MODS_M), ", ".join(G.GROUPS_M)),
   all(fresh))


def plab(label, p):
    """The label of `x_p`: the parity `g` or `u` added, before a pair number `(1)`, `(2)` if there is one."""
    if label.endswith(")") and "(" in label:
        i = label.rindex("(")
        return label[:i] + p + label[i:]
    return label + p


def copies(g):
    """(x, y, z) -> list of the coupling matrices of the table (for a parity product, those of the base)."""
    t = table(g)
    labels = [i["label"] for i in t["irreps"]]
    base = t["group"].get("parity_product_of")
    if not base:
        return {(labels.index(c["x"]), labels.index(c["y"]), labels.index(c["z"])): c["cg"] for c in t["couplings"]}
    out = {}
    bl = [i["label"] for i in table(base)["irreps"]]
    for (x, y, z), cg in copies(base).items():
        for p in "gu":
            for q in "gu":
                r = "g" if p == q else "u"
                out[(labels.index(plab(bl[x], p)), labels.index(plab(bl[y], q)), labels.index(plab(bl[z], r)))] = cg
    return out


def zq_float(a):
    v = 0
    for m, c in a.items():
        f = c * (2 ** (m & 1) * 3 ** ((m >> 1) & 1) * 5 ** ((m >> 2) & 1)) ** 0.5
        v += f * (1j if (m >> 3) & 1 else 1)
    return v


agree, scale, wit = [], [], []
for g in G.GROUPS_M:
    I = G.info_m(g)
    t = table(g)
    data = G.read(os.path.join(LEAN, "Tab%sData.lean" % g))
    cps = copies(g)
    agree.append(t["group"]["order"] == I["n_el"] and [i["dim"] for i in t["irreps"]] == I["d"]
                 and {k: len(v) for k, v in cps.items()} == I["mult"])
    for (x, y, z), mt in I["mult"].items():
        for k in range(mt):
            name = ("c%d_%d_%d" % (x, y, z)) if mt == 1 else ("c%d_%d_%d_%d" % (x, y, z, k))
            cm = [[zq_float(e) / I["s"] for e in row] for row in G.zq_matrix(data, name)]
            ref = cps[(x, y, z)][k]
            nu, nw, nN = I["nus"][(x, y, z, k)]
            lam2 = zq_float(nu).real / I["s"] ** 2
            # the scale: lambda = <ref, cm> (ref is normalized: each column has norm 1)
            lam = sum(ref[r][c] * cm[r][c] for r in range(len(ref)) for c in range(len(ref[0]))) / len(ref[0])
            dev = max(abs(cm[r][c] - lam * ref[r][c]) for r in range(len(ref)) for c in range(len(ref[0])))
            scale.append(dev < 1e-8 and abs(lam * lam - lam2) < 1e-8 * max(1, lam2) and abs(lam) > 1e-8)
            wit.append(G.zq_mul(nu, nw) == {0: nN} and nN != 0)
ok("   order, dimensions, channels and numbers of copies agree with the tables", all(agree))
ok("   every copy is the coupling of the table times lambda, lambda^2 = nu / s^2", all(scale),
   "%d copies" % len(scale))
ok("   the witnesses nu * nw = nN != 0", all(wit))
try:
    G.info_m("C3v")
    r3 = ""
except SystemExit as e:
    r3 = str(e)
ok("   control: C3v is refused in this mode (no multiplicity)", "no multiplicity" in r3, r3)


# 5. The double groups with time reversal.
fresh = []
for name, text in MODS_T.items():
    with open(os.path.join(LEAN, name + ".lean"), encoding="utf-8") as f:
        fresh.append(f.read() == text and ("import LeanFS.%s\n" % name) in top)
ok("5. the %d modules of the double groups %s are what the generator writes, all imported"
   % (len(MODS_T), ", ".join(g + "*" for g in G.GROUPS_T)), all(fresh))


def cnum(v):
    return complex(v[0], v[1]) if isinstance(v, list) else complex(v)


def mat(a):
    return [[cnum(v) for v in row] for row in a]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def kron(A, B):
    return [[A[i // len(B)][j // len(B[0])] * B[i % len(B)][j % len(B[0])] for j in range(len(A[0]) * len(B[0]))]
            for i in range(len(A) * len(B))]


def cj(A):
    return [[v.conjugate() for v in row] for row in A]


def tp(A):
    return [list(r) for r in zip(*A)]


def dist(A, B):
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


agree, scale, wit, amat, tconv = [], [], [], [], []
for g in G.GROUPS_T:
    I = G.info_t(g)
    gd = g + "_double"
    t = table(gd)
    data = G.read(os.path.join(LEAN, "Tab%sStarData.lean" % g))
    cps = copies(gd)
    agree.append(t["group"]["order"] == I["n_el"] and [i["dim"] for i in t["irreps"]] == I["d"]
                 and {k: len(v) for k, v in cps.items()} == I["mult"])
    for (x, y, z), mt in I["mult"].items():
        for k in range(mt):
            name = ("c%d_%d_%d" % (x, y, z)) if mt == 1 else ("c%d_%d_%d_%d" % (x, y, z, k))
            cm = [[zq_float(e) / I["s"] for e in row] for row in G.zq_matrix(data, name)]
            ref = mat(cps[(x, y, z)][k])
            nu, nw, nN = I["nus"][(x, y, z, k)]
            lam2 = zq_float(nu).real / I["s"] ** 2
            lam = sum(ref[r][c].conjugate() * cm[r][c] for r in range(len(ref)) for c in range(len(ref[0]))) / len(ref[0])
            dev = max(abs(cm[r][c] - lam * ref[r][c]) for r in range(len(ref)) for c in range(len(ref[0])))
            scale.append(dev < 1e-8 and abs(abs(lam) ** 2 - lam2) < 1e-8 * max(1, lam2) and abs(lam) > 1e-8)
            wit.append(G.zq_mul(nu, nw) == {0: nN} and nN != 0)
    A = [mat(i["T"]) for i in t["irreps"]]
    R = [[mat(m) for m in i["matrices"]] for i in t["irreps"]]
    for x in range(I["n"]):
        amat.append(dist([[zq_float(v) / I["s"] for v in row] for row in I["A"][x]], A[x]) < 1e-12)
        sq = mm(A[x], cj(A[x]))
        one = [[1 if i == j else 0 for j in range(len(sq))] for i in range(len(sq))]
        amat.append(dist(mm(sq, sq), one) < 1e-9)
        amat.append(all(dist(mm(A[x], cj(Rg)), mm(Rg, A[x])) < 1e-9 for Rg in R[x]))
    for (x, y, z), cl in cps.items():
        K = kron(A[x], A[y])
        for B in cl:
            B = mat(B)
            tconv.append(dist(mm(K, cj(B)), mm(B, A[z])) < 1e-9
                         and dist(mm(tp(cj(B)), K), mm(A[z], tp(B))) < 1e-9)
ok("   order, dimensions, channels and numbers of copies agree with the tables", all(agree))
ok("   every copy is the coupling of the table times lambda, |lambda|^2 = nu / s^2", all(scale),
   "%d copies" % len(scale))
ok("   the witnesses nu * nw = nN != 0", all(wit))
ok("   the time-reversal matrices are those of the tables; A r^* = r A, (A A^*)^2 = 1", all(amat),
   "%d facts" % len(amat))
ok("   the couplings are in real form, (A (x) A) B^* = B A_z and B^H (A (x) A) = A_z B^T", all(tconv),
   "%d couplings" % len(tconv))
try:
    G.info_t("C3v")
    r5 = ""
except SystemExit as e:
    r5 = str(e)
ok("   control: C3v* is refused (a complex pair, no time-reversal matrix)", "time-reversal" in r5, r5)


# 6. The groups with complex pairs.
fresh = []
for name, text in MODS_C.items():
    with open(os.path.join(LEAN, name + ".lean"), encoding="utf-8") as f:
        fresh.append(f.read() == text and ("import LeanFS.%s\n" % name) in top)
ok("6. the %d modules of the %d groups with complex pairs are what the generator writes, all imported"
   % (len(MODS_C), len(G.GROUPS_C)), all(fresh))
agree, scale, wit, pair, bmat = [], [], [], [], []
for gs in G.GROUPS_C:
    I = G.info_c(gs)
    gd = (gs[:-4] + "_double") if gs.endswith("Star") else gs
    t = table(gd)
    data = G.read(os.path.join(LEAN, "Tab%sData.lean" % gs))
    cps = copies(gd)
    agree.append(t["group"]["order"] == I["n_el"] and [i["dim"] for i in t["irreps"]] == I["d"]
                 and {k: len(v) for k, v in cps.items()} == I["mult"])
    for (x, y, z), mt in I["mult"].items():
        for k in range(mt):
            name = ("c%d_%d_%d" % (x, y, z)) if mt == 1 else ("c%d_%d_%d_%d" % (x, y, z, k))
            cm = [[zq_float(e) / I["s"] for e in row] for row in G.zq_matrix(data, name)]
            ref = mat(cps[(x, y, z)][k])
            nu, nw, nN = I["nus"][(x, y, z, k)]
            lam2 = zq_float(nu).real / I["s"] ** 2
            lam = sum(ref[r][c].conjugate() * cm[r][c] for r in range(len(ref)) for c in range(len(ref[0]))) / len(ref[0])
            dev = max(abs(cm[r][c] - lam * ref[r][c]) for r in range(len(ref)) for c in range(len(ref[0])))
            scale.append(dev < 1e-8 and abs(abs(lam) ** 2 - lam2) < 1e-8 * max(1, lam2) and abs(lam) > 1e-8)
            wit.append(G.zq_mul(nu, nw) == {0: nN} and nN != 0)
    labels = [i["label"] for i in t["irreps"]]
    R = [[mat(m) for m in i["matrices"]] for i in t["irreps"]]
    for x, i in enumerate(t["irreps"]):
        pair.append(I["sg"][x] == (labels.index(i["partner"]) if i.get("partner") is not None else x))
        B = [[zq_float(v) / I["s"] for v in row] for row in I["B"][x]]
        y = I["sg"][x]
        one = [[1 if a == b else 0 for b in range(len(B))] for a in range(len(B))]
        bmat.append(dist(mm(B, tp(cj(B))), one) < 1e-12)
        bmat.append(all(dist(mm(B, cj(Sg)), mm(Rg, B)) < 1e-9 for Rg, Sg in zip(R[x], R[y])))
ok("   order, dimensions, channels and numbers of copies agree with the tables", all(agree))
ok("   every copy is the coupling of the table times lambda, |lambda|^2 = nu / s^2", all(scale),
   "%d copies" % len(scale))
ok("   the witnesses nu * nw = nN != 0", all(wit))
ok("   the pairing is the partner of the table", all(pair), "%d irreps" % len(pair))
ok("   the time-reversal matrices are unitary, b r(sigma x)^* = r(x) b", all(bmat), "%d facts" % len(bmat))
r6, r7 = "", ""
try:
    G.info_c("C3v")
except SystemExit as e:
    r6 = str(e)
try:
    G.info_c("C2vStar")
except SystemExit as e:
    r7 = str(e)
ok("   control: C3v is refused (real irreps)", "real" in r6, r6)
ok("   control: C2v* is refused (time reversal on every irrep)", "time-reversal" in r7, r7)

print("FAIL" if FAIL else "all ok", len(FAIL))
sys.exit(1 if FAIL else 0)
