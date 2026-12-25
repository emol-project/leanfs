"""The LeanFS table format (`leanfs-table/1`): reader, writer and verifier. Standard library only.

A table is one JSON file. Every file has
  "format": "leanfs-table/1",
  "kind":   "group" | "cfp" | ... (below),
  "name":   a short name,
  "description", "convention": free text (the phase and basis choices, in words),
  "generator": the script that wrote it, "lean": the LeanFS modules / theorems behind it.

Numbers. A complex number is [re, im]; a real number may be a plain float. Every matrix is a list of rows.
Where a real value v has v^2 = p/q for small p, q, the table may carry the exact value as the string
"p/q" or "-p/q" (the signed square: v = sign * sqrt(p/q)), in a parallel field named "<field>_ssq" (null where the
square is not such a fraction);
`verify` checks it against the float.

kind "group" (a finite group G given inside SU(2) x {E, I}: elements (U, parity)):
  "group": {"order", "elements": [[U, parity], ...] (U a 2x2 complex matrix), "double": bool,
            "inversion": bool, "abelian": bool, "parity_product_of": name or null}
     For a single (spatial) group the elements are one lift (U, p) of each rotation; the products are taken
     modulo U -> -U ("double": false). For a double group the elements are all of G* ("double": true).
  "irreps": [{"label", "dim", "fs" (Frobenius-Schur indicator 1, 0, -1), "spinor" (rho(-1) = -1),
              "parity" ("g", "u" or null), "real" (all matrices real), "partner" (label of the complex
              conjugate irrep, for fs = 0), "matrices": [rho(g) for g in elements], "T": A or null,
              "basis": text}]
     rho is unitary. For fs != 0, the time reversal acts as v -> A conj(v) with rho(g) A = A conj(rho(g)),
     A unitary, A conj(A) = fs (a real basis has A = 1).
  "couplings": [{"x", "y", "z", "mult", "sym": [+1/-1 per copy] (only for x = y: symmetric / antisymmetric
                 under the exchange), "cg": [B_0, B_1, ...]}]
     B_r is the (dim x * dim y) x (dim z) matrix of an isometric intertwiner X_z -> X_x (x) X_y (row index
     i * dim y + j), B_r^dag B_s = delta_rs.
  "six": [{"abcd": [a, b, c, d], "left": [[e, r, s], ...], "right": [[f, r', s'], ...], "F": matrix}]
     F[(e r s), (f r' s')] = tr(L^dag R) / dim d with L = (B^(ab e)_r (x) 1) B^(ec d)_s and
     R = (1 (x) B^(bc f)_r') B^(af d)_s' : the unitary change from ((ab)c) to (a(bc)) (the 6-Gamma,
     `CorepSixJ`, `CatSixJ`: the associator).
  "nine": [{"abcd": [a, b, c, d], "g": g, "left": [[e, f, r, s, t], ...], "right": [[h, k, r', s', t'], ...],
            "N": matrix}]
     the 9-Gamma: the unitary change from ((ab)e (cd)f) g to ((ac)h (bd)k) g, through the middle exchange
     b <-> c (`NineGamma.nine`): N[(e f r s t), (h k r' s' t')] = tr(L^dag P R) / dim g with
     L = (B^(ab e)_r (x) B^(cd f)_s) B^(ef g)_t, R = (B^(ac h)_r' (x) B^(bd k)_s') B^(hk g)_t' and P the exchange
     X_a X_c X_b X_d -> X_a X_b X_c X_d.
  "subduction" (optional): [{"from": "l=1" or "j=1/2", "to": label, "copy": c, "C": matrix}] the columns of C
     are the standard basis of the irrep inside the space of the real spherical harmonics Y_lm (m = -l..l,
     the real form) or of |j m> (m = j..-j).

kind "cfp" (tools/gen_shells.py; tools/lftab_migrate.py for the atomic d shell):
  "shell": {...}, "labels": [names of the label entries], "states": {n: [labels]},
  "cfp": [{"n", "child", "parent", "value", "value_ssq"}]

kind "optensor" (tools/gen_optensor.py): the unit double tensors W^(kappa k) inside a shell,
  "shell": {...}, "kappas": [[kappa, copy], ...],
  "operators": [{"kappa", "c", "k", "n", "bra", "ket", "r", "value", "value_ssq"}]  (see the generator)

kind "shellops" (tools/gen_shellops.py): all coupled products of up to four creation and annihilation operators
  inside a shell, operator on the left: "shell": {...}, "states": {n: [labels]},
  "ops": [{"op", "inner", "kappa", "2k", "dn"}], "elements": [{"o" (index into "ops"), "bra", "ket" ([n, v, 2S,
  Gamma, tau]), "value", "value_ssq"}]  (see the generator and docs/SHELL_ENGINE.md)

kind "atomops" (tools/gen_atomops.py): one- and two-body reduced elements in the atomic shells d^n, f^n, j^n,
  "cfp": the file of the cfp whose states are used, "states": {n: [labels]},
  "operators": {"U<k>", "V1<k>", "P<...>", "F<k>": [[n, x, y, value, value_ssq]]}, x, y numbers in "states"

kind "conventions" (tools/gen_conventions.py): the bases and the couplings of other books against a group table,
  "books": {name: {"basis": {irrep: {"label", "components", "W"}}, "gauge": [{"x", "y", "z", "g"}]}}, "errata"

kind "branching" (tools/gen_branch.py): a group table restricted to the one of a subgroup (see the generator)

kind "chains" (tools/gen_chain_patterns.py): the cases of coinciding shells for the Hamiltonian, with the spin
  recoupling numbers: "two_electron", "one_electron": [{"pattern", "order", "eps", "groups", "shape", "spin"}]

kind "csfme" (tools/gen_csfme.py): test numbers, the coefficient of every reduced integral in the matrix elements
  between the CSFs of small examples: "group", "shells", "integrals", "sectors": [{"n", "Gamma", "2S", "csfs",
  "npairs", "pairs": [{"bra", "ket", "h": [[a, d, value, value_ssq]], "X": [[a, b, c, d, kappa, value, value_ssq]],
  "H"}]}]  (see the generator)

kind "shellops_ls" (tools/gen_lsp.py): the atomic p shell of LS coupling, reduced elements R of a+, a~ and their coupled
  products of two between the terms [v, 2S, 2L] (docs/SHELL_ENGINE.md, section 24): "ops": [{"op", "2kS", "2kL", "dn"}],
  "elements": [{"o", "bra", "ket", "value", "value_ssq"}]

kind "real_harmonics" (tools/gen_realharm.py): the real spherical harmonics r of docs/SHELL_ENGINE.md, section 24,
  item 1, as Cartesian polynomials: "lmax", "functions": [{"l", "m", "kind", "index", "N2_pi", "Q", "AB", "poly"}]

kind "rank_O3" (tools/gen_rank_o3.py): the fields "axial" and "tensor2" of O(3) in the basis r (docs/SHELL_ENGINE.md,
  section 26, item 1) in the form of the point-group tables: "irreps" [{"label", "L", "parity"}], "axial", "tensor2"

The kinds "shellops", "chains", "csfme" also have "contract": the major version of docs/SHELL_ENGINE.md whose
conventions the numbers follow (tables/shell_contract.json, tools/gen_contract.py).

Usage:
  python tools/lftab.py verify FILE...    check every file (exit 1 on a failure)
  python tools/lftab.py info FILE...      print a summary
In Python: `t = lftab.load(path)` gives the dict with all numbers as complex (or float), plus
`t["_mul"]` (the multiplication table of the group) for kind "group".
"""
import cmath
import itertools
import json
import math
import os
import random
import sys
from fractions import Fraction

FORMAT = "leanfs-table/1"
CONTRACT = "shell-contract/1"       # the major version of docs/SHELL_ENGINE.md (tools/gen_contract.py)
TOL = 1e-9


# ---------------------------------------------------------------- numbers
def num(v):
    if isinstance(v, list):
        return complex(v[0], v[1])
    return v


def mat(M):
    return [[num(v) for v in row] for row in M]


def enc_num(v, digits=13):
    v = complex(v)
    re, im = round(v.real, digits) + 0.0, round(v.imag, digits) + 0.0
    return re if im == 0.0 else [re, im]


def enc_mat(M, digits=13):
    return [[enc_num(v, digits) for v in row] for row in M]


def ssq(v, maxden=100000):
    """The signed square 'p/q' of a real v with v^2 = p/q (q <= maxden), else None.

    A guess from a float: only for tables whose squares are all rational. An irrational square can pass as a wrong
    fraction; such shells take their strings from tools/hpshell.py (checks/check_exact_squares.py)."""
    v = complex(v)
    if abs(v.imag) > TOL:
        return None
    x = v.real
    if abs(x) < TOL:
        return "0"
    f = Fraction(x * x).limit_denominator(maxden)
    if abs(math.sqrt(f.numerator / f.denominator) - abs(x)) > 1e-11:
        return None
    s = "" if x > 0 else "-"
    return f"{s}{f.numerator}" if f.denominator == 1 else f"{s}{f.numerator}/{f.denominator}"


def ssq_value(s):
    if s is None:
        return None
    neg = s.startswith("-")
    f = Fraction(s.lstrip("-"))
    v = math.sqrt(f.numerator / f.denominator)
    return -v if neg else v


def ssq_mat(M):
    """Exact strings for a real matrix, or None if some entry is not a signed square."""
    out = []
    for row in M:
        r = []
        for v in row:
            s = ssq(v)
            if s is None:
                return None
            r.append(s)
        out.append(r)
    return out


# ---------------------------------------------------------------- small linear algebra
def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def dag(A):
    return [[complex(A[j][i]).conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]


def ident(n):
    return [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def maxdiff(A, B):
    return max((abs(a - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb)), default=0.0)


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def ltens(M, k, V):
    """(M (x) 1_k) V."""
    q = len(M[0])
    out = []
    for col in zip(*V):
        X = [col[i * k:(i + 1) * k] for i in range(q)]
        out.append([sum(M[p][i] * X[i][j] for i in range(q)) for p in range(len(M)) for j in range(k)])
    return [list(r) for r in zip(*out)]


def rtens(k, M, V):
    """(1_k (x) M) V."""
    q = len(M[0])
    out = []
    for col in zip(*V):
        out.append([sum(M[p][j] * col[i * q + j] for j in range(q)) for i in range(k) for p in range(len(M))])
    return [list(r) for r in zip(*out)]


def tens2(A, B, V):
    """(A (x) B) V."""
    return ltens(A, len(B), rtens(len(A[0]), B, V))


def swap_mid(da, db, dc, dd):
    """P : X_a X_c X_b X_d -> X_a X_b X_c X_d as a permutation of flat indices (target <- source)."""
    perm = []
    for a in range(da):
        for b in range(db):
            for c in range(dc):
                for d in range(dd):
                    perm.append(((a * dc + c) * db + b) * dd + d)
    return perm


# ---------------------------------------------------------------- SU(2): spins and real harmonics
def wigner(tj, U):
    """D^j(U), j = tj/2, in the basis |j m>, m = j, j-1, ..., -j (index k = j - m), from the symmetric powers of
    U in SU(2): |j m> ~ up^(j+m) down^(j-m), U up = U00 up + U10 down (Condon-Shortley)."""
    from math import comb, factorial
    a, b, c, d = U[0][0], U[1][0], U[0][1], U[1][1]
    n = tj
    D = [[0j] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1):
        p, q = n - k, k
        coef = {}
        for s in range(p + 1):
            for t in range(q + 1):
                e = s + t
                coef[e] = coef.get(e, 0) + comb(p, s) * a ** s * b ** (p - s) * comb(q, t) * c ** t * d ** (q - t)
        for e, v in coef.items():
            k2 = n - e
            D[k2][k] = v * math.sqrt(factorial(n - k2) * factorial(k2)) / math.sqrt(factorial(p) * factorial(q))
    return D


def real_order(l):
    """The order of the real harmonics: m = 0, 1, -1, 2, -2, ... (for l = 1: z, x, y)."""
    out = [0]
    for m in range(1, l + 1):
        out += [m, -m]
    return out


def real_C(l):
    """Columns: the real harmonics (in real_order) in the basis |l m>, m = l..-l:
    Y_l,m>0 = ((-1)^m Y_lm + Y_l,-m)/sqrt 2, Y_l,-m = i (Y_l,-m - (-1)^m Y_lm)/sqrt 2."""
    n = 2 * l + 1
    idx = lambda m: l - m
    cols = []
    r2 = 1 / math.sqrt(2)
    for m in real_order(l):
        col = [0j] * n
        if m == 0:
            col[idx(0)] = 1
        elif m > 0:
            col[idx(m)] = (-1) ** m * r2
            col[idx(-m)] = r2
        else:
            mu = -m
            col[idx(-mu)] = 1j * r2
            col[idx(mu)] = -1j * (-1) ** mu * r2
        cols.append(col)
    return [list(r) for r in zip(*cols)]


def harmonic_rep(els, l):
    """The real harmonics of degree l under the elements (U, p): real orthogonal matrices, parity (-1)^l."""
    C = real_C(l)
    Cd = dag(C)
    out = []
    for U, p in els:
        M = mm(mm(Cd, wigner(2 * l, U)), C)
        s = (-1) ** (l * p)
        out.append([[complex(s * v.real, 0.0) if abs(v.imag) < 1e-10 else s * v for v in row] for row in M])
    return out


def harmonic_names(l):
    return [f"Y{l},{m}" for m in real_order(l)]


# ---------------------------------------------------------------- the group
def ukey(U, p, modsign):
    vals = [complex(v) for r in U for v in r]
    if modsign:
        for v in vals:
            if abs(v) > 1e-6:
                if v.real < -1e-6 or (abs(v.real) <= 1e-6 and v.imag < 0):
                    vals = [-w for w in vals]
                break
    return tuple(round(v.real, 6) + 0.0 for v in vals) + tuple(round(v.imag, 6) + 0.0 for v in vals) + (p,)


def mul_table(elements, double):
    idx = {ukey(U, p, not double): i for i, (U, p) in enumerate(elements)}
    tab = []
    for U, p in elements:
        row = []
        for V, q in elements:
            W = [[sum(U[i][k] * V[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            row.append(idx[ukey(W, p ^ q, not double)])
        tab.append(row)
    return tab


# ---------------------------------------------------------------- loading
def load(path):
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    if t.get("format") != FORMAT:
        raise ValueError(f"{path}: not {FORMAT}")
    if t["kind"] == "group":
        g = t["group"]
        g["elements"] = [(mat(U), p) for U, p in g["elements"]]
        for r in t["irreps"]:
            r["matrices"] = [mat(M) for M in r["matrices"]]
            if r.get("T") is not None:
                r["T"] = mat(r["T"])
        for c in t["couplings"]:
            c["cg"] = [mat(B) for B in c["cg"]]
        for s in t.get("six", []):
            s["F"] = mat(s["F"])
        for s in t.get("nine", []):
            s["N"] = mat(s["N"])
        for s in t.get("subduction", []):
            s["C"] = mat(s["C"])
        t["_mul"] = mul_table(g["elements"], g["double"])
        t["_irrep"] = {r["label"]: r for r in t["irreps"]}
        t["_cg"] = {(c["x"], c["y"], c["z"]): c["cg"] for c in t["couplings"]}
    return t


def parity_label(label, par):
    """The label of (X, g/u) in G x C_i: Sigma+ -> Sigmag+, E(1) -> Eg(1), A1 -> A1g."""
    if label.startswith("Sigma"):
        return label[:-1] + par + label[-1]
    if label.endswith(")"):
        return label[:-3] + par + label[-3:]
    return label + par


def expand_parity(t, base):
    """For a table t with "parity_product_of", the couplings and 6-Gamma from its base table (both loaded):
    (X p) (x) (Y q) -> (Z pq) has the couplings of X (x) Y -> Z, and the 6-Gamma of (A p)(B q)(C r) -> (D s), with
    s = pqr, is that of A B C -> D with the intermediate labels given their parities."""
    mulp = {("g", "g"): "g", ("g", "u"): "u", ("u", "g"): "u", ("u", "u"): "g"}
    cg = {}
    for (x, y, z), Bs in base["_cg"].items():
        for p in "gu":
            for q in "gu":
                cg[(parity_label(x, p), parity_label(y, q), parity_label(z, mulp[(p, q)]))] = Bs
    six = []
    for s in base.get("six", []):
        a, b, c, d = s["abcd"]
        for p in "gu":
            for q in "gu":
                for r in "gu":
                    pe, pf = mulp[(p, q)], mulp[(q, r)]
                    pd = mulp[(pe, r)]
                    six.append({"abcd": [parity_label(a, p), parity_label(b, q), parity_label(c, r),
                                         parity_label(d, pd)],
                                "left": [[parity_label(e, pe), i, j] for e, i, j in s["left"]],
                                "right": [[parity_label(f, pf), i, j] for f, i, j in s["right"]],
                                "F": s["F"]})
    return cg, six


def dump(t, path):
    out = {k: v for k, v in t.items() if not k.startswith("_")}
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(out, fh, separators=(",", ":"), ensure_ascii=False)
        fh.write("\n")


# ---------------------------------------------------------------- recomputation (shared with the generators)
def six_block(dim, labels, cg, a, b, c, d):
    """left, right, F for the 6-Gamma of (a b c -> d); cg maps (x, y, z) -> [B_r]."""
    left, right, Ls, Rs = [], [], [], []
    for e in labels:
        for r, Br in enumerate(cg.get((a, b, e), [])):
            for s, Bs in enumerate(cg.get((e, c, d), [])):
                left.append([e, r, s])
                Ls.append(ltens(Br, dim[c], Bs))
    for f in labels:
        for r, Br in enumerate(cg.get((b, c, f), [])):
            for s, Bs in enumerate(cg.get((a, f, d), [])):
                right.append([f, r, s])
                Rs.append(rtens(dim[a], Br, Bs))
    F = [[sum(complex(L[k][i]).conjugate() * R[k][i] for k in range(len(R)) for i in range(dim[d])) / dim[d]
          for R in Rs] for L in Ls]
    return left, right, F


def nine_block(dim, labels, cg, a, b, c, d, g):
    """left, right, N for the 9-Gamma of ((ab)(cd) -> g) against ((ac)(bd) -> g)."""
    left, right, Ls, Rs = [], [], [], []
    for e in labels:
        for f in labels:
            for r, Br in enumerate(cg.get((a, b, e), [])):
                for s, Bs in enumerate(cg.get((c, d, f), [])):
                    for t, Bt in enumerate(cg.get((e, f, g), [])):
                        left.append([e, f, r, s, t])
                        Ls.append(tens2(Br, Bs, Bt))
    perm = swap_mid(dim[a], dim[b], dim[c], dim[d])
    for h in labels:
        for k in labels:
            for r, Br in enumerate(cg.get((a, c, h), [])):
                for s, Bs in enumerate(cg.get((b, d, k), [])):
                    for t, Bt in enumerate(cg.get((h, k, g), [])):
                        right.append([h, k, r, s, t])
                        R = tens2(Br, Bs, Bt)
                        Rs.append([R[perm[i]] for i in range(len(R))])
    N = [[sum(complex(L[k][i]).conjugate() * R[k][i] for k in range(len(R)) for i in range(dim[g])) / dim[g]
          for R in Rs] for L in Ls]
    return left, right, N


# ---------------------------------------------------------------- verification
class Report:
    def __init__(self, name):
        self.name, self.fails, self.n = name, [], 0

    def check(self, label, ok, detail=""):
        self.n += 1
        if not ok:
            self.fails.append(label + (": " + detail if detail else ""))

    def line(self):
        if self.fails:
            return f"FAIL {self.name}: " + "; ".join(self.fails[:5]) + (" ..." if len(self.fails) > 5 else "")
        return f"ok   {self.name}: {self.n} checks"


def is_unitary(M):
    return maxdiff(mm(dag(M), M), ident(len(M))) < 1e-8


def verify_group(t, path, rng, full=True):
    R = Report(path)
    els, mul = t["group"]["elements"], t["_mul"]
    n = len(els)
    R.check("order", n == t["group"]["order"], f"{n} != {t['group']['order']}")
    R.check("multiplication table is a group (Latin square)",
            all(len(set(row)) == n for row in mul) and all(len({mul[i][j] for i in range(n)}) == n for j in range(n)))
    irr = t["irreps"]
    dim = {r["label"]: r["dim"] for r in irr}
    labels = [r["label"] for r in irr]
    trunc = t["group"].get("truncated", False)
    if not trunc:
        R.check("sum of dim^2 = |G|", sum(d * d for d in dim.values()) == n, str(sum(d * d for d in dim.values())))
    if t["group"].get("parity_product_of"):
        import os
        bpath = os.path.join(os.path.dirname(path), t["group"]["parity_product_of"] + ".json")
        base = load(bpath)
        cgx, sixx = expand_parity(t, base)
        t = dict(t)
        t["_cg"] = cgx
        t["couplings"] = [{"x": x, "y": y, "z": z, "cg": Bs, "mult": len(Bs)} for (x, y, z), Bs in cgx.items()
                          if x in t["_irrep"] and y in t["_irrep"] and z in t["_irrep"]]
        t["six"] = sixx[:400]
    chi = {}
    pairs = [(i, j) for i in range(n) for j in range(n)] if n <= 60 or full else \
        [(rng.randrange(n), rng.randrange(n)) for _ in range(4000)]
    for r in irr:
        Ms = r["matrices"]
        L = r["label"]
        R.check(f"{L}: unitary", all(is_unitary(M) for M in Ms))
        R.check(f"{L}: homomorphism", all(maxdiff(mm(Ms[i], Ms[j]), Ms[mul[i][j]]) < 1e-8 for i, j in pairs))
        if r.get("real"):
            R.check(f"{L}: real", all(abs(complex(v).imag) < 1e-12 for M in Ms for row in M for v in row))
        chi[L] = [trace(M) for M in Ms]
        fs = sum(chi[L][mul[i][i]] for i in range(n)) / n
        R.check(f"{L}: Frobenius-Schur indicator", abs(fs - r["fs"]) < 1e-8, f"{fs}")
        if r.get("T") is not None:
            A = r["T"]
            R.check(f"{L}: T unitary, A conj A = fs", is_unitary(A) and
                    maxdiff(mm(A, conjm(A)), [[r["fs"] * v for v in row] for row in ident(r["dim"])]) < 1e-8)
            R.check(f"{L}: T commutes", all(maxdiff(mm(M, A), mm(A, conjm(M))) < 1e-8 for M in Ms))
    for x in labels:
        for y in labels:
            ip = sum(a * complex(b).conjugate() for a, b in zip(chi[x], chi[y])) / n
            R.check(f"characters orthonormal {x},{y}", abs(ip - (1 if x == y else 0)) < 1e-8)
    # couplings
    cg = t["_cg"]
    for x in labels:
        for y in labels:
            for z in labels:
                m = round((sum(a * b * complex(c).conjugate() for a, b, c in zip(chi[x], chi[y], chi[z])) / n).real)
                Bs = cg.get((x, y, z), [])
                R.check(f"multiplicity {x}{y}{z}", len(Bs) == m, f"{len(Bs)} != {m}")
    gens = range(n)
    for c in t["couplings"]:
        x, y, z = c["x"], c["y"], c["z"]
        Rx, Ry, Rz = t["_irrep"][x]["matrices"], t["_irrep"][y]["matrices"], t["_irrep"][z]["matrices"]
        Bs = c["cg"]
        ok = all(maxdiff(mm(kron(Rx[g], Ry[g]), B), mm(B, Rz[g])) < 1e-8 for g in gens for B in Bs)
        R.check(f"cg {x}{y}{z} intertwines", ok)
        for r, Br in enumerate(Bs):
            for s, Bs_ in enumerate(Bs):
                G = mm(dag(Br), Bs_)
                R.check(f"cg {x}{y}{z} orthonormal", maxdiff(G, ident(dim[z]) if r == s else
                                                             [[0] * dim[z] for _ in range(dim[z])]) < 1e-8)
        if c.get("real_form"):
            Ax, Ay, Az = (t["_irrep"][q]["T"] for q in (x, y, z))
            Axy = kron(Ax, Ay)
            R.check(f"cg {x}{y}{z} commutes with T",
                    all(maxdiff(mm(Axy, conjm(B)), mm(B, Az)) < 1e-8 for B in Bs))
        if x == y and c.get("sym") is not None:
            dx = dim[x]
            for B, sg in zip(Bs, c["sym"]):
                SB = [B[(j % dx) * dx + j // dx] for j in range(dx * dx)]
                R.check(f"cg {x}{x}{z} exchange sign", maxdiff(SB, [[sg * v for v in row] for row in B]) < 1e-8)
        if c.get("cg_ssq") is not None:
            for B, S in zip(Bs, c["cg_ssq"]):
                if S is not None:
                    R.check(f"cg {x}{y}{z} exact", maxdiff(B, [[ssq_value(s) for s in row] for row in S]) < 1e-9)
    # 6-Gamma and 9-Gamma: recompute
    for s in t.get("six", []):
        a, b, c_, d = s["abcd"]
        left, right, F = six_block(dim, labels, cg, a, b, c_, d)
        R.check(f"six {s['abcd']} labels", left == s["left"] and right == s["right"])
        R.check(f"six {s['abcd']} value", maxdiff(F, s["F"]) < 1e-8)
        R.check(f"six {s['abcd']} unitary", is_unitary(s["F"]))
    for s in t.get("nine", []):
        a, b, c_, d = s["abcd"]
        left, right, N = nine_block(dim, labels, cg, a, b, c_, d, s["g"])
        R.check(f"nine {s['abcd']} labels", left == s["left"] and right == s["right"])
        R.check(f"nine {s['abcd']} value", maxdiff(N, s["N"]) < 1e-8)
        R.check(f"nine {s['abcd']} unitary", is_unitary(s["N"]))
    # pentagon on a sample (with the stored 6-Gamma where present, else recomputed)
    if t.get("six"):
        sixd = {tuple(s["abcd"]): s for s in t["six"]}
        R.check("pentagon (sample)", pentagon_sample(t, sixd, labels, dim, cg, rng, min(len(sixd), 60)))
    harm = {}
    for s in t.get("subduction", []):
        C = s["C"]
        z = s["to"]
        R.check(f"subduction {s['from']}->{z} isometric", maxdiff(mm(dag(C), C), ident(dim[z])) < 1e-8)
        if s["from"].startswith("l="):
            l = int(s["from"][2:])
            if l not in harm:
                harm[l] = harmonic_rep(els, l)
            Rz = t["_irrep"][z]["matrices"]
            R.check(f"subduction {s['from']}->{z} intertwines",
                    all(maxdiff(mm(harm[l][g], C), mm(C, Rz[g])) < 1e-8 for g in range(n)))
    if t.get("subduction"):
        # the copies of each irrep in each l are complete and orthogonal
        for l in sorted(harm):
            cols = [col for s in t["subduction"] if s["from"] == f"l={l}" for col in zip(*s["C"])]
            G = [[sum(complex(a).conjugate() * b for a, b in zip(u, v)) for v in cols] for u in cols]
            R.check(f"subduction l={l} complete", len(cols) == 2 * l + 1 and maxdiff(G, ident(len(cols))) < 1e-8)
    return R


def pentagon_sample(t, sixd, labels, dim, cg, rng, k, forced=None):
    """((ab)c)d -> a(b(cd)) two ways, as unitary maps between coupling trees, on random quintuples."""
    def F(a, b, c, d):
        key = (a, b, c, d)
        if key in sixd:
            s = sixd[key]
            return s["left"], s["right"], s["F"]
        return six_block(dim, labels, cg, a, b, c, d)

    def tree_left(a, b, c, d, z):    # ((ab)e c)f d -> z : basis vectors as maps
        out = {}
        for e in labels:
            for r, B1 in enumerate(cg.get((a, b, e), [])):
                for f in labels:
                    for s, B2 in enumerate(cg.get((e, c, f), [])):
                        for u, B3 in enumerate(cg.get((f, d, z), [])):
                            out[(e, r, f, s, u)] = ltens(ltens(B1, dim[c], B2), dim[d], B3)
        return out

    def tree_right(a, b, c, d, z):   # a (b (cd)g)h -> z
        out = {}
        for g in labels:
            for r, B1 in enumerate(cg.get((c, d, g), [])):
                for h in labels:
                    for s, B2 in enumerate(cg.get((b, g, h), [])):
                        for u, B3 in enumerate(cg.get((a, h, z), [])):
                            out[(g, r, h, s, u)] = rtens(dim[a], rtens(dim[b], B1, B2), B3)
        return out

    ok = True
    blocks = sorted(sixd) or [None]
    for it in range(k):
        # the first move uses a stored block (a b c -> f); d and z are random with a nonempty tree
        blk = rng.choice(blocks) if forced is None else forced
        if blk is None:
            a, b, c = (rng.choice(labels) for _ in range(3))
        else:
            a, b, c = blk[:3]
        cand = [(d, z) for d in labels for z in labels if tree_left(a, b, c, d, z)] if blk is not None else []
        if blk is not None and not cand:
            continue
        d, z = rng.choice(cand) if cand else (rng.choice(labels), rng.choice(labels))
        TL, TR = tree_left(a, b, c, d, z), tree_right(a, b, c, d, z)
        if not TL:
            continue
        # direct overlap
        def ov(P, Q):
            return sum(complex(p).conjugate() * q for rp, rq in zip(P, Q) for p, q in zip(rp, rq)) / dim[z]
        direct = {(kl, kr): ov(TL[kl], TR[kr]) for kl in TL for kr in TR}
        # through the 6-Gamma: ((ab)c)d -> (a(bc))d -> a((bc)d) -> a(b(cd))
        # first: F(a b c -> f) on the inner tree, then F(a, (bc)=w, d -> z), then F(b c d -> h)
        comp = {}
        for kl in TL:
            e, r, f, s, u = kl
            l1, r1, F1 = F(a, b, c, f)
            i1 = l1.index([e, r, s])
            for j1, (w, r2, s2) in enumerate(r1):      # a (bc)w -> f, with s2 the a w -> f copy
                c1 = F1[i1][j1]
                if abs(c1) < 1e-14:
                    continue
                l2, r2_, F2 = F(a, w, d, z)               # ((a w)f d) -> z  to  a (w d)h -> z
                i2 = l2.index([f, s2, u])
                for j2, (h, rh, sh) in enumerate(r2_):
                    c2 = F2[i2][j2]
                    if abs(c2) < 1e-14:
                        continue
                    l3, r3, F3 = F(b, c, d, h)            # ((bc)w d) -> h  to  b (cd)g -> h
                    i3 = l3.index([w, r2, rh])
                    for j3, (g, rg, sg) in enumerate(r3):
                        kr = (g, rg, h, sg, sh)
                        comp[(kl, kr)] = comp.get((kl, kr), 0) + c1 * c2 * F3[i3][j3]
        for key, v in direct.items():
            if abs(v - comp.get(key, 0)) > 1e-8:
                ok = False
    return ok


def verify_cfp(t, path):
    R = Report(path)
    for c in t["cfp"]:
        if c.get("value_ssq") is not None:
            R.check(f"cfp exact {c['n']} {c['child']} {c['parent']}", abs(ssq_value(c["value_ssq"]) - c["value"]) < 1e-9)
    R.check("states listed", all(str(c["n"]) in t["states"] for c in t["cfp"]))
    return R


def verify_optensor(t, path):
    R = Report(path)
    R.check("reconstruction (Wigner-Eckart) at generation", t["checks"]["reconstruction_max_error"] < 1e-9)
    for o in t["operators"]:
        if o.get("value_ssq") is not None:
            R.check(f"exact {o['kappa']} {o['k']} {o['n']}", abs(ssq_value(o["value_ssq"]) - o["value"]) < 1e-9)
    return R


def verify_shellops(t, path):
    R = Report(path)
    R.check("reconstruction (Wigner-Eckart) at generation", t["checks"]["reconstruction_max_error"] < 1e-9)
    for e in t["elements"]:
        R.check("operator index", 0 <= e["o"] < len(t["ops"]))
        o = t["ops"][e["o"]]
        R.check("electron numbers", e["bra"][0] - e["ket"][0] == o["dn"])
        R.check("states listed", e["bra"][1:] in t["states"][str(e["bra"][0])] and
                e["ket"][1:] in t["states"][str(e["ket"][0])])
        if e.get("value_ssq") is not None:
            R.check(f"exact {o['op']} {e['bra']} {e['ket']}", abs(ssq_value(e["value_ssq"]) - e["value"]) < 1e-9)
    return R


def verify_csfme(t, path):
    """The form only; the numbers are compared with determinants by checks/check_csfme.py."""
    R = Report(path)
    num = {tuple(r[:-1]): r[-1] for r in t["integrals"]["h"] + t["integrals"]["X"]}
    for s in t["sectors"]:
        R.check("npairs", s["npairs"] == len(s["csfs"]) ** 2 >= len(s["pairs"]))
        for c in s["csfs"]:
            R.check("one entry per shell", len(c) == len(t["shells"]))
            R.check("electrons and the last coupling", sum(x[0][0] for x in c) == s["n"] and
                    c[-1][1:] == [s["Gamma"], s["2S"]])
        for p in s["pairs"]:
            rows = p["h"] + p["X"]
            R.check("labels listed", all(tuple(r[:-2]) in num for r in rows))
            R.check("exact", all(abs(ssq_value(r[-1]) - r[-2]) < 1e-12 for r in rows))
            R.check("H", abs(sum(r[-2] * num[tuple(r[:-2])] for r in rows) - p["H"]) < 1e-10)
    return R


def verify_atomops(t, path):
    """Exact values, states, and the electron numbers; the elements are recomputed by checks/check_atom.py."""
    R = Report(path)
    with open(os.path.join(os.path.dirname(path), t["cfp"]), encoding="utf-8") as fh:
        st = json.load(fh)["states"]
        R.check("states of the cfp", all(st.get(n) == x for n, x in t["states"].items()))
    N = {int(n): len(x) for n, x in t["states"].items()}
    for op, rows in t["operators"].items():
        dn = 2 if op[0] == "P" else 0
        for n, x, y, v, s in rows:
            R.check(f"{op} {n} {x} {y}", x < N[n] and y < N[n - dn] and (dn or x <= y) and abs(ssq_value(s) - v) < 1e-9)
    return R


def verify_conventions(t, path):
    """Unitarity; the couplings of the books are compared by checks/check_conventions.py."""
    R = Report(path)
    for b, d in t["books"].items():
        for x, w in d["basis"].items():
            R.check(f"{b} basis {x}", is_unitary(mat(w["W"])))
        for q in d["gauge"]:
            R.check(f"{b} gauge {q['x']} {q['y']} {q['z']}", is_unitary(mat(q["g"])))
    return R


def verify_branching(t, path):
    """Unitarity and the exact values; the intertwining and the factors are checked by checks/check_branch.py."""
    R = Report(path)
    if "parity_product_of" in t:
        R.check("core table", os.path.exists(os.path.join(os.path.dirname(path), t["parity_product_of"] + ".json")))
        return R
    col = {}
    for b in t["branches"]:
        col.setdefault(b["from"], []).append(mat(b["C"]))
        if b.get("C_ssq") is not None:
            R.check(f"exact {b['from']} {b['to']}", max(abs(ssq_value(v) - complex(w)) for r1, r2 in
                                                        zip(b["C_ssq"], mat(b["C"])) for v, w in zip(r1, r2)) < 1e-9)
    for x, Cs in col.items():
        R.check(f"unitary {x}", is_unitary([[v for C in Cs for v in C[i]] for i in range(len(Cs[0]))]))
    return R


def verify(path, full=True):
    t = load(path)
    rng = random.Random(1)
    if t["kind"] == "branching":
        return verify_branching(t, path)
    if t["kind"] == "atomops":
        return verify_atomops(t, path)
    if t["kind"] == "conventions":
        return verify_conventions(t, path)
    if t["kind"] == "group":
        return verify_group(t, path, rng, full)
    if t["kind"] == "optensor":
        return verify_optensor(t, path)
    if t["kind"] == "shellops":
        return verify_shellops(t, path)
    if t["kind"] == "csfme":
        return verify_csfme(t, path)
    if t["kind"] == "shellops_j":
        R = Report(path)
        R.check("operators", len(t["ops"]) > 0)
        for e in t["elements"]:
            R.check(f"exact {e['o']} {e['bra']} {e['ket']}", 0 <= e["o"] < len(t["ops"]) and
                    e["value_ssq"] is not None and abs(ssq_value(e["value_ssq"]) - e["value"]) < 1e-9)
        return R
    if t["kind"] == "shellops_ls":
        R = Report(path)
        R.check("operators", len(t["ops"]) > 0)
        for e in t["elements"]:
            o = t["ops"][e["o"]] if 0 <= e["o"] < len(t["ops"]) else None
            R.check(f"exact {e['o']} {e['bra']} {e['ket']}", o is not None and e["value_ssq"] is not None and
                    abs(ssq_value(e["value_ssq"]) - e["value"]) < 1e-9)
            R.check("electron numbers", o is not None and e["bra"][0] - e["ket"][0] == o["dn"])
            R.check("states listed", e["bra"][1:] in t["states"][str(e["bra"][0])] and
                    e["ket"][1:] in t["states"][str(e["ket"][0])])
        return R
    if t["kind"] == "real_harmonics":
        R = Report(path)
        for l in range(t["lmax"] + 1):
            fs = [f for f in t["functions"] if f["l"] == l]
            R.check(f"l = {l}: 2l + 1 functions in order", [f["index"] for f in fs] == list(range(2 * l + 1)))
            for f in fs:
                num, den = (int(x) for x in f["N2_pi"].split("/"))
                R.check(f"l = {l} {f['m']}{f['kind']}: N positive, poly homogeneous of degree l, integer",
                        num > 0 and den > 0 and all(i + j + k == l and isinstance(c, int) and c for i, j, k, c in f["poly"]))
        return R
    if t["kind"] == "rank_O3":
        R = Report(path)
        lab = {r["label"]: (r["L"], r["parity"]) for r in t["irreps"]}
        ax = t["axial"]
        R.check("pseudoscalar L = 0, odd", lab.get(ax["pseudoscalar"]) == (0, 1))
        for c in ax["components"]:
            R.check(f"axial {c['irrep']}: L = 1 even, 3 unit vectors", lab.get(c["irrep"]) == (1, 0) and
                    lab.get(c["polar"]) == (1, 1) and len(c["e"]) == 3 and
                    all(abs(sum(x * x for x in v) - 1) < 1e-12 for v in c["e"]))
        for c in t["tensor2"]:
            R.check(f"tensor {c['irrep']}: L = 2 even, 5 traceless symmetric, exact", lab.get(c["irrep"]) == (2, 0) and
                    len(c["T"]) == 5 and all(abs(M[0][0] + M[1][1] + M[2][2]) < 1e-12 and
                                             all(M[a][b] == M[b][a] for a in range(3) for b in range(3)) for M in c["T"])
                    and all(abs(ssq_value(s) - x) < 1e-15 for M, S in zip(c["T"], c["T_ssq"]) for r, rs in zip(M, S)
                            for x, s in zip(r, rs)))
        return R
    if t["kind"] == "chains":
        R = Report(path)
        R.check("75 + 3 cases", len(t["two_electron"]) == 75 and len(t["one_electron"]) == 3)
        for c in t["two_electron"] + t["one_electron"]:
            for e in c["spin"]:
                R.check(f"exact {c['pattern']}", e["value_ssq"] is not None and
                        abs(ssq_value(e["value_ssq"]) - e["value"]) < 1e-9)
        return R
    return verify_cfp(t, path)


def info(path):
    t = load(path)
    if t["kind"] == "group":
        g = t["group"]
        irr = ", ".join(f"{r['label']}({r['dim']})" for r in t["irreps"])
        print(f"{path}: group {t['name']}, |G| = {g['order']}, double {g['double']}; irreps {irr}; "
              f"{len(t['couplings'])} couplings, {len(t.get('six', []))} 6-Gamma, {len(t.get('nine', []))} 9-Gamma")
    elif t["kind"] == "branching":
        print(f"{path}: branching {t['name']}, " + (f"parity product of {t['parity_product_of']}" if "parity_product_of"
              in t else f"{len(t['branches'])} branches, {sum(len(f['f']) for f in t['factors'])} factors"))
    elif t["kind"] == "atomops":
        print(f"{path}: operators of the {t['name']}, {sum(len(r) for r in t['operators'].values())} elements")
    elif t["kind"] == "conventions":
        print(f"{path}: conventions of {', '.join(t['books'])} for {t['name']}, "
              f"{sum(len(b['gauge']) for b in t['books'].values())} gauges, {len(t['errata'])} errata")
    elif t["kind"] == "chains":
        print(f"{path}: {t['name']}, {len(t['two_electron'])} + {len(t['one_electron'])} cases")
    elif t["kind"] == "rank_O3":
        print(f"{path}: rank fields of {t['name']}, pseudoscalar {t['axial']['pseudoscalar']}")
    elif t["kind"] == "real_harmonics":
        print(f"{path}: {t['name']}, {len(t['functions'])} functions")
    elif t["kind"] in ("shellops", "shellops_ls"):
        print(f"{path}: shell operators {t['name']}, {len(t['ops'])} operators, {len(t['elements'])} elements")
    elif t["kind"] == "csfme":
        ps = [p for s in t["sectors"] for p in s["pairs"]]
        print(f"{path}: {t['name']}, {len(ps)} of {sum(s['npairs'] for s in t['sectors'])} pairs not zero, "
              f"{sum(len(p['h']) + len(p['X']) for p in ps)} coefficients")
    elif t["kind"] == "optensor":
        print(f"{path}: unit tensors {t['name']}, {len(t['operators'])} elements")
    else:
        print(f"{path}: cfp {t['name']}, {len(t['cfp'])} entries")


def main(argv):
    if len(argv) < 2 or argv[0] not in ("verify", "info"):
        print(__doc__.split("Usage:")[1])
        return 2
    bad = 0
    for p in argv[1:]:
        if argv[0] == "info":
            info(p)
        else:
            R = verify(p)
            print(R.line())
            bad += bool(R.fails)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
