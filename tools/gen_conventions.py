#!/usr/bin/env python3
"""The conventions of the books for the groups O and Td against tables/lf/O_double.json: tables/lf/conventions_O.json (format
`leanfs-table/1`, kind "conventions"). Standard library only.

Every book has a basis of each irrep, given by functions, and couplings in that basis (transcribed; the transcription is not distributed, see SRC).
  "basis": {irrep of LeanFS: {"label", "components", "W"}}   the book's component a is sum_i W[i][a] e_i, e_i the basis of
        LeanFS; W is the unitary matrix that intertwines, its phase fixed by the functions of the book
  "gauge": [{"x", "y", "z", "g"}]   the copy r of the book's coupling is sum_s B_s g[s][r], B_s the couplings of LeanFS:
        B(book)_r = sum_s B_s g[s][r]; g unitary (a phase when the multiplicity is one)
Koster gives couplings <u^x v^y | psi^z>; Griffith gives V with <a alpha b beta | c gamma> = sqrt(dim c) V(a b c; ...) (real
components); Piepho and Schatz (Butler's basis) give 3jm, invariants of the product of three kets: the coupling is
<a alpha b beta | c gamma> = sqrt(dim c) sum_g' conj 3jm(a b c; alpha beta g') J(g', gamma), J the invariant of c c A1 times
sqrt(dim c).
A misprint of a book shows as a tensor that is not an intertwiner, not as a phase: see ERRATA.
Usage: python tools/gen_conventions.py
"""
import cmath
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402

# the tables of the books, transcribed: not distributed (they are the books'); BOOK_TABLES = the directory of the file
SRC = os.path.join(os.environ.get("BOOK_TABLES") or os.path.join(ROOT, "notes", "books"), "conventions_O.txt")
OUT = os.path.join(ROOT, "tables", "lf", "conventions_O.json")
# (book, place, printed, correct, {entry of the transcription: the printed values} or None for a label)
ERRATA = [
    ("Koster", "Table 83, p. 90, Gamma2 x Gamma4, third row", "label psi^5_yz (printed twice)", "psi^5_xy", None),
    ("Koster", "Table 83, p. 91, Gamma3 x Gamma6", "psi^8_-3/2 = u_2 v_1/2, psi^8_3/2 = -u_2 v_-1/2, with the rows +-1/2 as printed",
     "both with the other sign (or the rows +-1/2 with the other sign): as printed the four rows are not a basis |3/2 m> of "
     "Gamma8, the one of all the other products", {("G3", "G6"): {("G8", "1", "-3/2"): "0 0 0 1", ("G8", "1", "3/2"): "0 0 -1 0"}}),
    ("Koster", "Table 83, p. 91, Gamma3 x Gamma7", "psi^8_-3/2 = -u_1 v_1/2, psi^8_3/2 = u_1 v_-1/2, with the rows +-1/2 as printed",
     "both with the other sign, as for Gamma3 x Gamma6",
     {("G3", "G7"): {("G8", "1", "-3/2"): "0 -1 0 0", ("G8", "1", "3/2"): "1 0 0 0"}}),
    ("Koster", "Table 83, p. 91, Gamma3 x Gamma8, psi^6_1/2, column u_1 v_1/2", "-1 sqrt2 (the bar of the fraction is missing)",
     "-1/sqrt2", {("G3", "G8"): {("G6", "1", "1/2"): "0 0 -2 0 -1/2 0 0 0"}}),
    ("Koster", "Table 83, p. 91, Gamma3 x Gamma8, fourth row", "label psi^7_-3/2", "psi^7_1/2", None),
    ("Koster", "Table 83, p. 95, Gamma5 x Gamma8, phi^8_-1/2, column u_xz v_-3/2", "sqrt5/sqrt20", "sqrt5/sqrt12",
     {("G5", "G8"): {("G8", "2", "-1/2"): "i5/12 0 -i1/20 0 5/20 0 1/20 0 0 0 0 i1/15"}}),
    ("Piepho-Schatz", "Table C.12.1, p. 573, T2 T2 E, zeta zeta theta", "1/sqrt3 (in the scan used; the sign may be lost there)",
     "-1/sqrt3", {("T2", "T2", "E"): {("z", "z", "th"): "1/3"}}),
]
NAMES = {"Koster": {"A1": ("G1", ["1"]), "A2": ("G2", ["1"]), "E": ("G3", ["1", "2"]), "T1": ("G4", ["x", "y", "z"]),
                    "T2": ("G5", ["yz", "xz", "xy"]), "E1/2": ("G6", ["-1/2", "1/2"]), "E5/2": ("G7", ["-1/2", "1/2"]),
                    "G3/2": ("G8", ["-3/2", "-1/2", "1/2", "3/2"])},
         "Griffith": {"A1": ("A1", ["1"]), "A2": ("A2", ["1"]), "E": ("E", ["th", "ep"]), "T1": ("T1", ["x", "y", "z"]),
                      "T2": ("T2", ["x", "y", "z"])}}
NAMES["Piepho-Schatz"] = NAMES["Griffith"]


def value(s):
    s = s.replace("!", "")
    sg = -1 if s[0] == "-" else 1
    s = s.lstrip("-")
    c = 1j if s[0] == "i" else 1
    return sg * c * math.sqrt(Fr(s.lstrip("i")))


def read(path=SRC):
    """{"Koster": {(x, y): {(z, copy, comp): row}}, other books: {(a, b, c): {(al, be, ga): value}}}"""
    out, book, cur, sign = {}, None, None, None
    for ln in open(path, encoding="utf-8"):
        w = ln.split("#")[0].split()
        if not w:
            continue
        if w[0] == "BOOK":
            book = out.setdefault(w[1], {})
        elif w[0] == "PROD":
            cur = book.setdefault((w[1], w[2]), {})
        elif w[0] == "TRIAD":
            cur = book.setdefault(tuple(w[1:4]), {})
            sign = -1 if w[4:] == ["-"] else 1
        else:
            i = w.index(":")
            key = tuple(k.replace("!", "") for k in w[:i])
            v = [value(x) for x in w[i + 1:]]
            cur[key] = (v, sign) if len(v) == 1 and sign else v
    return out


def functions(els, book):
    """{irrep: the matrices of the elements on the book's functions}"""
    r1 = L.harmonic_rep(els, 1)                              # z, x, y
    r2 = L.harmonic_rep(els, 2)                              # z2, xz, yz, x2-y2, xy
    r3 = L.harmonic_rep(els, 3)

    def sub(M, idx, c=None):
        c = c or [1] * len(idx)
        return [[M[i][j] * c[b] * complex(c[a]).conjugate() / abs(c[a]) ** 2 for b, j in enumerate(idx)]
                for a, i in enumerate(idx)]
    one = [[[1]] for _ in els]
    a2 = [[[M[4][4]]] for M in r3]                           # xyz
    ps = book == "Piepho-Schatz"
    out = {"A1": one, "A2": a2}
    out["E"] = [sub(M, [0, 3], [-1, 1] if ps else None) for M in r2]
    out["T1"] = [sub(M, [1, 2, 0], [-1, 1j, 1] if ps else None) for M in r1]
    out["T2"] = [sub(M, [2, 1, 4], [-1j, 1, 1j] if ps else None) for M in r2]
    if book == "Koster":
        rev = [1, 0]
        out["E1/2"] = [[[U[i][j] for j in rev] for i in rev] for U, _ in els]
        out["E5/2"] = [[[a2[g][0][0] * x for x in row] for row in out["E1/2"][g]] for g in range(len(els))]
        W = [L.wigner(3, U) for U, _ in els]
        out["G3/2"] = [[[M[i][j] for j in (3, 2, 1, 0)] for i in (3, 2, 1, 0)] for M in W]
    return out


def intertwiner(A, B):
    """unitary W with A(g) W = W B(g), from the average over the group; W[i][a], A the matrices of LeanFS"""
    n = len(A[0])
    for i0 in range(n):
        for a0 in range(n):
            W = [[sum(A[g][i][i0] * complex(B[g][a][a0]).conjugate() for g in range(len(A))) for a in range(n)]
                 for i in range(n)]
            nr = math.sqrt(sum(abs(v) ** 2 for r in W for v in r) / n)
            if nr > 1e-6:
                # phase: the first component that is not zero of the first book vector is positive
                z = next(W[i][0] for i in range(n) if abs(W[i][0]) > 1e-9 * nr)
                ph = z / abs(z)
                return [[v / nr / ph for v in r] for r in W]
    raise ValueError("no intertwiner")


def tensors(book, data):
    """[(x, y, z, copy, matrix (dim x dim y) x dim z in the basis of the book)] with the irreps in the names of LeanFS"""
    nm = NAMES[book]
    if book == "Koster":
        inv = {v[0]: (k, v[1]) for k, v in nm.items()}
        out = []
        for (x, y), rows in data.items():
            X, Y = inv[x], inv[y]
            cols = {}
            for (z, cp, comp), row in rows.items():
                cols.setdefault((z, cp), {})[comp] = row
            for (z, cp), r in cols.items():
                Z = inv[z]
                if sorted(r) != sorted(Z[1]):
                    raise ValueError(f"components of {x} {y} {z}: {sorted(r)}")
                out.append((X[0], Y[0], Z[0], int(cp) - 1,
                            [[complex(r[c][i]) for c in Z[1]] for i in range(len(X[1]) * len(Y[1]))]))
        return out
    V = {}
    for (a, b, c), rows in data.items():
        for (al, be, ga), (v, sg) in rows.items():
            if book == "Griffith":
                V[(a, al), (b, be), (c, ga)] = v[0]
            else:
                for p in ((0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)):
                    t = ((a, al), (b, be), (c, ga))
                    u = tuple(t[i] for i in p)
                    w = v[0] * (1 if p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else sg)
                    if abs(V.get(u, w) - w) > 1e-12:
                        raise ValueError(f"permutation sign {u}")
                    V[u] = w
    out = []
    for (a, b, c) in sorted({tuple(q[0] for q in k) for k in V}):
        A, B, C = nm[a][1], nm[b][1], nm[c][1]
        T = [[V.get(((a, al), (b, be), (c, ga)), 0) for ga in C] for al in A for be in B]
        if book == "Piepho-Schatz":
            J = [[V.get(((c, g1), (c, g2), ("A1", "1")), 0) * math.sqrt(len(C)) for g2 in C] for g1 in C]
            T = [[complex(sum(T[i][g] * J[g][g2] for g in range(len(C)))).conjugate() for g2 in range(len(C))]
                 for i in range(len(T))]
        out.append((a, b, c, 0, [[v * math.sqrt(len(C)) for v in r] for r in T]))
    return out


def from_gauges(t, S):
    """the tensors of a book, as `tensors`, rebuilt from the stored bases and gauges"""
    W = {x: L.mat(b["W"]) for x, b in S["basis"].items()}
    out = []
    for q in S["gauge"]:
        x, y, z, g, B = q["x"], q["y"], q["z"], L.mat(q["g"]), t["_cg"][(q["x"], q["y"], q["z"])]
        for r in range(len(g[0])):
            M = [[sum(b[i][j] * g[s][r] for s, b in enumerate(B)) for j in range(len(B[0][0]))] for i in range(len(B[0]))]
            out.append((x, y, z, r, L.mm(L.mm(L.dag(L.kron(W[x], W[y])), M), W[z])))
    return out


def compare(t, book, data):
    """(bases, gauges, problems)"""
    els = t["group"]["elements"]
    irr = {r["label"]: r["_m"] for r in t["irreps"]}
    fun = functions([(U, p) for U, p in t["_els"]], book)
    W = {x: intertwiner(irr[x], fun[x]) for x in fun}
    prob, groups = [], {}
    for x, y, z, cp, T in tensors(book, data):
        # into the basis of LeanFS: (Wx (x) Wy) T Wz^dag
        M = L.mm(L.mm(L.kron(W[x], W[y]), T), L.dag(W[z]))
        groups.setdefault((x, y, z), []).append((cp, M))
    gau = []
    for (x, y, z), Ms in sorted(groups.items()):
        B = t["_cg"].get((x, y, z))
        if B is None:
            prob.append((x, y, z, "not allowed"))
            continue
        dz = len(B[0][0])
        Ms.sort(key=lambda q: q[0])
        g = [[L.trace(L.mm(L.dag(b), M)) / dz for _, M in Ms] for b in B]
        res = 0
        for r, (_, M) in enumerate(Ms):
            S = [[sum(b[i][j] * g[s][r] for s, b in enumerate(B)) for j in range(dz)] for i in range(len(M))]
            res = max(res, L.maxdiff(S, M))
        if res > 1e-9 or len(Ms) != len(B) or not L.is_unitary(g):
            prob.append((x, y, z, f"residual {res:.3f}, {len(Ms)} of {len(B)} copies"))
        gau.append((x, y, z, g))
    return W, gau, prob, els


def load_group():
    t = L.load(os.path.join(ROOT, "tables", "lf", "O_double.json"))
    t["_els"] = [(L.mat(U), p) for U, p in t["group"]["elements"]]
    for r in t["irreps"]:
        r["_m"] = [L.mat(M) for M in r["matrices"]]
    return t


def main():
    t = load_group()
    D = read()
    out = {"format": L.FORMAT, "kind": "conventions", "name": "O, Td", "group": "O_double.json",
           "convention": __doc__.split("Usage:")[0].strip(), "generator": "tools/gen_conventions.py",
           "lean": ["RacahGauge", "Covariance"], "books": {}, "errata": [
               dict(zip(("book", "place", "printed", "correct"), e)) for e in ERRATA]}
    for book, data in D.items():
        W, gau, prob, _ = compare(t, book, data)
        for p in prob:
            print("PROBLEM", book, p)
        ph = {}
        for x, y, z, g in gau:
            if len(g) == 1:
                k = f"{cmath.phase(g[0][0]) / math.pi:+.2f} pi"
                ph[k] = ph.get(k, 0) + 1
        print(book, len(gau), "couplings; phases", ph, "; multiplicity two:", [(x, y, z) for x, y, z, g in gau if len(g) > 1])
        out["books"][book] = {"basis": {x: {"label": NAMES[book][x][0], "components": NAMES[book][x][1], "W": L.enc_mat(w)}
                                        for x, w in W.items()},
                              "gauge": [{"x": x, "y": y, "z": z, "g": L.enc_mat(g)} for x, y, z, g in gau]}
    L.dump(out, OUT)


if __name__ == "__main__":
    main()
