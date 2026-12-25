#!/usr/bin/env python3
"""The real basis of the atomic orbitals (docs/SHELL_ENGINE.md, section on the real basis; hexpr R36, item 1).

hexpr's basis of the irrep l: r = real spherical harmonics (Condon-Shortley), components in the order
m = 0, 1c, 1s, 2c, 2s, ...;  r_0 = |l 0>, r_mc = (|l -m> + (-1)^m |l m>)/sqrt2, r_ms = i (|l -m> - (-1)^m |l m>)/sqrt2;
t = i^(l mod 2) r.  B^(l1 l2 -> L)_(ab, c) = sum conj(U1) conj(U2) <l1 m1 l2 m2|L M> U  (columns of U: the components of t).

1. r from these formulas and the complex harmonics is the Cartesian table (x, y, z for l = 1; x^2 - y^2, xy, ... with
   positive leading coefficients), l <= 3, at sample points; with the constants N of the table in SHELL_ENGINE.md
   section 24, item 1 (CONST), r = N * polynomial on the unit sphere.
1b. The table tables/lf/real_harmonics.json (tools/gen_realharm.py; hexpr R40, item 1): N * polynomial of every row equals
   r from the formulas and the complex harmonics, l <= 6, at random points of the sphere; for l <= 3 its constants and
   polynomials are those of the table of section 24, item 1 (CONST, cart).
2. t is fixed by T|l m> = (-1)^(l-m) |l -m> (LeanFS/RealBasis.lean, TFix); l <= 6.
3. B is real (RealBasis.coup_real) and orthogonal (complete over L), l1, l2 <= 3.
4. B against integrals of the Cartesian real harmonics computed by quadrature:
     int r_a r_b r_c dOmega = g_L B_(ab, c) i^((lc mod 2) - (la mod 2) - (lb mod 2)),
     g_L = sqrt((2l1+1)(2l2+1)/(4 pi (2L+1))) <l1 0 l2 0|L 0>.
Controls (must fail): t = r for odd l (B not real); one changed sign of a Cartesian harmonic (4 fails); the row 4s of the
JSON table with the opposite sign (1b fails).
Standard library only.
"""
import cmath
import json
import math
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from gen_shellops_j import cg as cgR  # noqa: E402
import gen_realharm as RH  # noqa: E402

FAIL = []
LMAX = 3
LTAB = 6


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def cg(l1, m1, l2, m2, L, M):
    """<l1 m1 l2 m2|L M>, integer l."""
    if m1 + m2 != M or abs(M) > L or not abs(l1 - l2) <= L <= l1 + l2:
        return 0.0
    return cgR(2 * l1, 2 * l2, l1 + l2 - L, l1 - m1, l2 - m2, L - M)


# ---- complex spherical harmonics (Condon-Shortley), own implementation
def legendre_coeffs(l):
    """coefficients of P_l(x), lowest power first (Rodrigues)."""
    c = [Fr(0)] * (2 * l + 1)
    for k in range(l + 1):                  # (x^2 - 1)^l
        c[2 * k] = Fr(math.comb(l, k) * (-1) ** (l - k))
    for _ in range(l):
        c = [c[i] * i for i in range(1, len(c))]
    return [x / (2 ** l * math.factorial(l)) for x in c]


def assoc(l, m, x):
    """P_l^m(x) without the Condon-Shortley phase, m >= 0."""
    c = legendre_coeffs(l)
    for _ in range(m):
        c = [c[i] * i for i in range(1, len(c))]
    return (1 - x * x) ** (m / 2) * sum(float(v) * x ** i for i, v in enumerate(c))


def Y(l, m, th, ph):
    am = abs(m)
    n = math.sqrt((2 * l + 1) / (4 * math.pi) * math.factorial(l - am) / math.factorial(l + am))
    y = (-1) ** am * n * assoc(l, am, math.cos(th)) * cmath.exp(1j * am * ph)
    return y if m >= 0 else (-1) ** am * y.conjugate()


# ---- the real basis
def comps(l):
    out = [(0, "")]
    for m in range(1, l + 1):
        out += [(m, "c"), (m, "s")]
    return out


def U(l, with_i=True):
    """U[mi][i]: the component m (index l - m... stored by m) of the basis vector i; dict m -> list over i."""
    ph = (1j if l % 2 else 1) if with_i else 1
    cols = []
    for m, k in comps(l):
        v = {mm: 0j for mm in range(-l, l + 1)}
        if m == 0:
            v[0] = 1
        elif k == "c":
            v[-m], v[m] = 1 / math.sqrt(2), (-1) ** m / math.sqrt(2)
        else:
            v[-m], v[m] = 1j / math.sqrt(2), -1j * (-1) ** m / math.sqrt(2)
        cols.append({mm: ph * x for mm, x in v.items()})
    return cols


def B(l1, l2, L, with_i=True):
    U1, U2, U3 = U(l1, with_i), U(l2, with_i), U(L, with_i)
    out = {}
    for a, u1 in enumerate(U1):
        for b, u2 in enumerate(U2):
            for c, u3 in enumerate(U3):
                s = 0j
                for m1 in range(-l1, l1 + 1):
                    for m2 in range(-l2, l2 + 1):
                        M = m1 + m2
                        if abs(M) <= L:
                            s += u1[m1].conjugate() * u2[m2].conjugate() * cg(l1, m1, l2, m2, L, M) * u3[M]
                out[a, b, c] = s
    return out


# ---- Cartesian real harmonics, unnormalized, positive leading coefficients
def cart(l, x, y, z, flip=None):
    r2 = x * x + y * y + z * z
    t = {0: [1.0],
         1: [z, x, y],
         2: [3 * z * z - r2, x * z, y * z, x * x - y * y, x * y],
         3: [z * (5 * z * z - 3 * r2), x * (5 * z * z - r2), y * (5 * z * z - r2), z * (x * x - y * y), x * y * z,
             x * (x * x - 3 * y * y), y * (3 * x * x - y * y)]}[l]
    if flip is not None and flip[0] == l:
        t = list(t)
        t[flip[1]] = -t[flip[1]]
    return t


def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


XS, WS = gauss_legendre(12)
NPH = 24
GRID = []
for x, w in zip(XS, WS):
    for j in range(NPH):
        ph = 2 * math.pi * j / NPH
        th = math.acos(x)
        GRID.append((th, ph, w * 2 * math.pi / NPH))


def point(th, ph):
    return math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)


# the positive constants of SHELL_ENGINE.md section 24, item 1 (the table): r = N * cart / |x|^l, N = sqrt(num / (den pi))
CONST = {0: [(1, 4)], 1: [(3, 4)] * 3,
         2: [(5, 16), (15, 4), (15, 4), (15, 16), (15, 4)],
         3: [(7, 16), (21, 32), (21, 32), (105, 16), (105, 4), (35, 32), (35, 32)]}


def cart_norm(flip=None):
    """Cartesian harmonics on the grid, normalized."""
    vals = {}
    for l in range(LMAX + 1):
        raw = [cart(l, *point(th, ph), flip=flip) for th, ph, _ in GRID]
        for i in range(2 * l + 1):
            n = math.sqrt(sum(w * r[i] ** 2 for (_, _, w), r in zip(GRID, raw)))
            vals[l, i] = [r[i] / n for r in raw]
    return vals


def main():
    # 1. the formulas give the Cartesian table
    C = cart_norm()
    worst = 0.0
    for l in range(LMAX + 1):
        cols = U(l, with_i=False)
        for i, u in enumerate(cols):
            for g, (th, ph, _) in enumerate(GRID[::7]):
                v = sum(u[m] * Y(l, m, th, ph) for m in range(-l, l + 1))
                worst = max(worst, abs(v - C[l, i][7 * g]))
    ok(f"1. r (formulas, complex harmonics) = Cartesian table, l <= {LMAX}: {worst:.1e}", worst < 1e-12)
    worst = 0.0
    for l in range(LMAX + 1):
        for i, (nu, de) in enumerate(CONST[l]):
            N = math.sqrt(nu / (de * math.pi))
            for g, (th, ph, _) in enumerate(GRID):
                worst = max(worst, abs(N * cart(l, *point(th, ph))[i] - C[l, i][g]))
    ok(f"1. the constants of the table: r = N * Cartesian polynomial on the unit sphere, l <= {LMAX}: {worst:.1e}",
       worst < 1e-12)

    # 1b. the JSON table, l <= 6
    tab = json.load(open(os.path.join(ROOT, "tables", "lf", "real_harmonics.json"), encoding="utf-8"))
    rows = {(f["l"], f["index"]): f for f in tab["functions"]}
    rng = random.Random(6)
    pts = [(math.acos(rng.uniform(-1, 1)), rng.uniform(0, 2 * math.pi)) for _ in range(40)]

    def table_error(rows):
        w = 0.0
        for l in range(LTAB + 1):
            for i, u in enumerate(U(l, with_i=False)):
                for th, ph in pts:
                    v = sum(u[m] * Y(l, m, th, ph) for m in range(-l, l + 1))
                    w = max(w, abs(v - RH.value(rows[l, i], *point(th, ph))))
        return w
    worst = table_error(rows)
    ok(f"1b. real_harmonics.json = r from the formulas, l <= {LTAB} ({len(rows)} functions): {worst:.1e}", worst < 1e-12)
    same = all(Fr(rows[l, i]["N2_pi"]) == Fr(*CONST[l][i]) for l in range(LMAX + 1) for i in range(2 * l + 1))
    worst = max(abs(RH.value(rows[l, i], *point(th, ph)) - math.sqrt(Fr(*CONST[l][i]) / math.pi)
                    * cart(l, *point(th, ph))[i]) for l in range(LMAX + 1) for i in range(2 * l + 1) for th, ph in pts)
    ok(f"1b. the JSON table for l <= {LMAX} is the table of section 24, item 1: constants equal {same}, {worst:.1e}",
       same and worst < 1e-12)

    # 2. t is fixed by T
    worst = 0.0
    for l in range(LTAB + 1):
        for u in U(l):
            for m in range(-l, l + 1):
                worst = max(worst, abs(u[m].conjugate() * (-1) ** (l - m) - u[-m]))
    ok(f"2. t fixed by T, l <= {LTAB}: {worst:.1e}", worst < 1e-14)

    # 3. B real and orthogonal; 4. against the integrals
    worst_im = worst_o = worst_g = 0.0
    for l1 in range(LMAX + 1):
        for l2 in range(LMAX + 1):
            cols = []                      # (L, c) -> vector over (a, b)
            for L in range(abs(l1 - l2), l1 + l2 + 1):
                Bm = B(l1, l2, L)
                worst_im = max(worst_im, max(abs(v.imag) for v in Bm.values()))
                for c in range(2 * L + 1):
                    cols.append([Bm[a, b, c].real for a in range(2 * l1 + 1) for b in range(2 * l2 + 1)])
                if L > LMAX or (l1 + l2 + L) % 2:
                    continue
                gL = math.sqrt((2 * l1 + 1) * (2 * l2 + 1) / (4 * math.pi * (2 * L + 1))) * cg(l1, 0, l2, 0, L, 0)
                ph = 1j ** ((L % 2) - (l1 % 2) - (l2 % 2))
                for a in range(2 * l1 + 1):
                    for b in range(2 * l2 + 1):
                        for c in range(2 * L + 1):
                            I = sum(w * C[l1, a][g] * C[l2, b][g] * C[L, c][g] for g, (_, _, w) in enumerate(GRID))
                            worst_g = max(worst_g, abs(I - gL * Bm[a, b, c] * ph))
            N = len(cols)
            for i in range(N):
                for j in range(N):
                    d = sum(x * y for x, y in zip(cols[i], cols[j]))
                    worst_o = max(worst_o, abs(d - (i == j)))
    ok(f"3. B real, l1, l2 <= {LMAX}: {worst_im:.1e}", worst_im < 1e-14)
    ok(f"3. B orthogonal and complete: {worst_o:.1e}", worst_o < 1e-13)
    ok(f"4. B = Gaunt integrals of the Cartesian harmonics (L <= {LMAX}): {worst_g:.1e}", worst_g < 1e-12)

    # controls
    im = max(abs(v.imag) for v in B(1, 2, 2, with_i=False).values())
    ok(f"control: t = r for odd l gives B(1 2 -> 2) with imaginary part {im:.2f} (must be > 0.1)", im > 0.1)
    Cf = cart_norm(flip=(2, 4))
    Bm = B(1, 1, 2)
    gL = math.sqrt(9 / (4 * math.pi * 5)) * cg(1, 0, 1, 0, 2, 0)
    bad = max(abs(sum(w * Cf[1, a][g] * Cf[1, b][g] * Cf[2, 4][g] for g, (_, _, w) in enumerate(GRID))
                  - gL * Bm[a, b, 4] * 1j ** (-2)) for a in range(3) for b in range(3))
    ok(f"control: sign of x y changed, Gaunt mismatch {bad:.2f} (must be > 0.1)", bad > 0.1)

    bad = dict(rows)
    bad[4, 8] = dict(bad[4, 8], poly=[[i, j, k, -c] for i, j, k, c in bad[4, 8]["poly"]])
    w = table_error(bad)
    ok(f"control: the row 4s of the JSON table with the opposite sign, error {w:.2f} (must be > 0.1)", w > 0.1)

    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
