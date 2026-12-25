#!/usr/bin/env python3
"""The two-electron spin-orbit integrals of an atom (docs/SHELL_ENGINE.md section 26, item 6; hexpr R38, item 3 (c),
step 4 of notes/PLAN_rank_atoms_20261217_ja.md). numpy.

The integrals are <a c| [grad_1(1/r_12) x p_1]_u |b d> (electron 1 in a, b; p = -i grad; hexpr's g_u of R29 are alpha^2/2
times these), components u in the order (z, x, y), reduced by section 19.5 (d) with kappa = 1 (the axial vector):
x^(k1 k2)(ab|cd). With f_k = r<^k / r>^(k+1), f_k' = d f_k / d r_1, R = P/r, p_l = l mod 2, rc(a, k, b) and E of
section 26, items 2 and 5:

  only k2 = k (l_c + l_d + k even) and k1 = k - 1, k, k + 1 occur, and
  x^(k1 k)(ab|cd) = i i^(p_a - p_k - p_b) E(k; c, d) int int R_a(r1) R_c R_d(r2)
                     { A [f_k' R_b + c f_k R_b / r1] / r1 + B f_k R_b' / r1 } r1^2 r2^2 dr1 dr2,
  A = -sqrt([k1]/3) rc(a, k, b) sqrt(l_b (l_b + 1)) sqrt([k1][l_b]) {k 1 k1; l_b l_a l_b},
  c = k + 1, 1, -k for k1 = k - 1, k, k + 1;  B = sqrt(k (k + 1) [k]/3) rc(a, k, b) for k1 = k, else 0.

 1. Pointwise: at fixed r1 != r2 and fixed values R_b(r1), R_b'(r1), the kernel on two spheres (no expansion; the
    gradient of the orbital b by differences of the Cartesian polynomials) reduces to the integrand above, all quartets
    l_a ... l_d <= 3, both orders of r1, r2; the rest of the Wigner-Eckart form is zero.
 2. Integrated: for Gaussian radial parts the reduced integrals of the formula (radial integrals over r1 < r2 and
    r1 > r2) equal those of an independent route: int rho_cd(2) grad_1(1/r_12) = grad V_cd(1), V_cd the potential of
    the charge rho_cd (Laplace), so the integral is the one-electron integral int phi_a (grad V_cd x p phi_b) d^3r,
    computed on a 3D grid with the Cartesian Gaussians and differences; no contact term (the kernel is integrable).
    The relation of section 19.5 (f): x(ba|cd) = -eta(k1; b, a) sqrt([a]/[b]) x(ab|cd) holds for the formula
    (it needs the integration by parts of R_b').
Controls: the factor i^(p_a - p_k - p_b) left out (1 fails); c = 1 for every k1 (1 fails); B left out (1 fails).
Usage: python3 checks/check_atom_so2.py
"""
import itertools
import math
import os
import random
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from check_atom_rank import rc  # noqa: E402
from check_fois_atom import Breal  # noqa: E402
from check_realbasis import CONST, cart  # noqa: E402
from atom import sixj, val  # noqa: E402

FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def six(*a):
    return val(float(sixj(*a)))


XS, WS = np.polynomial.legendre.leggauss(18)
NPH = 36
PTS, WT = [], []
for x, w in zip(XS, WS):
    for j in range(NPH):
        ph = 2 * math.pi * j / NPH
        s = math.sqrt(1 - x * x)
        PTS.append((s * math.cos(ph), s * math.sin(ph), x))
        WT.append(w * 2 * math.pi / NPH)
PTS, WT = np.array(PTS), np.array(WT)


def cartv(l, P):
    """N * cart(l) at the 3D points P [n, 3], vectorized: [component, point]"""
    x, y, z = P[:, 0], P[:, 1], P[:, 2]
    c = np.array(cart(l, x, y, z), dtype=float) if l else np.ones((1, len(P)))
    return c * np.array([math.sqrt(n / (d * math.pi)) for n, d in CONST[l]])[:, None]


H = {l: cartv(l, PTS) for l in range(4)}


def grad(f, P, h=1e-3):
    """fourth-order central differences of f (returns [..., n]) at P [n, 3]: [..., n, 3]"""
    out = []
    for u in range(3):
        e = np.zeros(3)
        e[u] = h
        out.append((8 * (f(P + e) - f(P - e)) - (f(P + 2 * e) - f(P - 2 * e))) / (12 * h))
    return np.stack(out, axis=-1)


def E(kap, a, b):
    return ((1j) ** (a % 2 - kap % 2 - b % 2) * rc(a, kap, b)).real


def coefs(k1, k, a, b, variant=""):
    """A, c, B of the formula"""
    A = -math.sqrt((2 * k1 + 1) / 3) * rc(a, k, b) * math.sqrt(b * (b + 1)) * math.sqrt((2 * k1 + 1) * (2 * b + 1)) * \
        six(2 * k, 2, 2 * k1, 2 * b, 2 * a, 2 * b)
    c = {k - 1: k + 1, k: 1, k + 1: -k}[k1] if variant != "c1" else 1
    B = math.sqrt(k * (k + 1) * (2 * k + 1) / 3) * rc(a, k, b) if (k1 == k and variant != "noB") else 0.0
    return A, c, B


def phase(a, b, k, variant=""):
    return 1j if variant == "nophase" else 1j * (1j) ** (a % 2 - k % 2 - b % 2)


def reduce1(a, b, c, d, X):
    """x^(k1 k2) of section 19.5 (d) with kappa = 1, and the rest"""
    out, rest = {}, X.copy()
    for k1 in range(abs(a - b), a + b + 1):
        for k2 in range(abs(c - d), c + d + 1):
            if not abs(k1 - k2) <= 1 <= k1 + k2:
                continue
            T = np.einsum("xyq,xji,ylk->qijkl", Breal(k1, k2, 1), Breal(k1, b, a), Breal(k2, d, c), optimize=True)
            x = (2 * k1 + 1) * (2 * k2 + 1) / ((2 * a + 1) * (2 * c + 1) * 3) * np.sum(T * X)
            rest = rest - x * T
            out[k1, k2] = x
    return out, np.abs(rest).max()


ZXY = ((0, 1), (1, 2), (2, 0))       # component q of (z, x, y): (g x G)_q = g_u G_v - g_v G_u


# ---------------------------------------------------------------- 1. pointwise
def kernel(r1, r2):
    D = r1 * PTS[:, None, :] - r2 * PTS[None, :, :]
    r = np.sqrt((D ** 2).sum(-1))
    return -D / (r ** 3)[..., None]                                # grad_1 (1/r12), [x, y, u]


def pointwise(a, b, r1, R0, dR, Gcd):

    def phib(P):
        q = np.sqrt((P ** 2).sum(-1))
        return cartv(b, P) / q ** b * (R0 + dR * (q - r1))

    Gb = -1j * grad(phib, r1 * PTS)                                # p phi_b, [j, x, u]
    X = np.zeros((3, 2 * a + 1, 2 * b + 1) + Gcd.shape[2:], complex)
    Aa = H[a] * WT[None, :]
    for q, (u, v) in enumerate(ZXY):
        X[q] = np.einsum("ix,xkl,jx->ijkl", Aa, Gcd[:, u], Gb[:, :, v], optimize=True) - \
            np.einsum("ix,xkl,jx->ijkl", Aa, Gcd[:, v], Gb[:, :, u], optimize=True)
    return X


def formula_point(a, b, c, d, k1, k2, r1, r2, R0, dR, variant=""):
    k = k2
    if (c + d + k) % 2 or not abs(k1 - k) <= 1 or not abs(a - b) <= k1 <= a + b:
        return 0.0
    f = min(r1, r2) ** k / max(r1, r2) ** (k + 1)
    df = k * f / r1 if r1 < r2 else -(k + 1) * f / r1
    A, cc, B = coefs(k1, k, a, b, variant)
    return phase(a, b, k, variant) * E(k, c, d) * (A * (df * R0 + cc * f * R0 / r1) / r1 + B * f * dR / r1)


def part1():
    print("== 1. the kernel at fixed r1 != r2 and fixed R_b(r1), R_b'(r1), reduced")
    worst = rest = 0.0
    ctrl = {"nophase": 0.0, "c1": 0.0, "noB": 0.0}
    n = 0
    seen = set()
    for r1, r2 in ((0.35, 1.0), (1.0, 0.35)):
        g = kernel(r1, r2)
        for c, d in itertools.product(range(4), repeat=2):
          Gcd = np.einsum("xyu,ky,ly,y->xukl", g, H[c], H[d], WT, optimize=True)
          for a, b in itertools.product(range(4), repeat=2):
            if (a + b + c + d) % 2:
                continue
            for R0, dR in ((1.0, 0.0), (0.0, 1.0), (0.7, -0.4)):
                X = pointwise(a, b, r1, R0, dR, Gcd)
                x, r_ = reduce1(a, b, c, d, X)
                rest = max(rest, r_)
                for (k1, k2), v in x.items():
                    want = formula_point(a, b, c, d, k1, k2, r1, r2, R0, dR)
                    worst = max(worst, abs(v - want))
                    for var in ctrl:
                        ctrl[var] = max(ctrl[var], abs(v - formula_point(a, b, c, d, k1, k2, r1, r2, R0, dR, var)))
                    if abs(want) > 1e-9:
                        seen.add((k1 - k2))
                    n += 1
    ok(f"1. {n} reduced integrals (all quartets l <= 3, both orders, three (R, R')): formula {worst:.1e}, "
       f"rest {rest:.1e}; k1 - k2 seen {sorted(seen)}", worst < 1e-8 and rest < 1e-8)
    for var, v in ctrl.items():
        ok(f"control: {var}: {v:.2f} (must be > 0.1)", v > 0.1)


# ---------------------------------------------------------------- 2. integrated, against grad V
class Shell:
    def __init__(self, l, alpha):
        self.l, self.alpha = l, alpha

    def R(self, r):
        return r ** self.l * np.exp(-self.alpha * r * r)

    def dR(self, r):
        return (self.l * r ** (self.l - 1) if self.l else 0.0) * np.exp(-self.alpha * r * r) - \
            2 * self.alpha * r * self.R(r)

    def phi(self, P):
        """the orbitals R(r) r_l = N cart(l) exp(-alpha r^2) at 3D points: [component, point]"""
        q2 = (P ** 2).sum(-1)
        return cartv(self.l, P) * np.exp(-self.alpha * q2)[None, :]


RMAX = 7.0
GL60 = np.polynomial.legendre.leggauss(60)


def radial_pot(sc, sd, kap, s):
    """U(s) = s^-(kap+1) int_0^s R_c R_d r^(kap+2) dr + s^kap int_s^RMAX R_c R_d r^(1-kap) dr, s an array"""
    g, w = GL60
    s = np.asarray(s, float)
    lo = (g[None, :] + 1) * s[:, None] / 2
    wl = w[None, :] * s[:, None] / 2
    hi = s[:, None] + (g[None, :] + 1) * (RMAX - s[:, None]) / 2
    wh = w[None, :] * (RMAX - s[:, None]) / 2
    f = lambda r: sc.R(r) * sd.R(r)  # noqa: E731
    return s ** -(kap + 1) * np.sum(wl * f(lo) * lo ** (kap + 2), 1) + s ** kap * np.sum(wh * f(hi) * hi ** (1 - kap), 1)


def true_X(sa, sb, sc, sd):
    """X_q[i, j, k, l] = int phi_a,i (grad V_cd,kl x (-i grad phi_b,j))_q d^3r"""
    a, b, c, d = sa.l, sb.l, sc.l, sd.l
    Gcd = {kap: np.einsum("kp,lp,mp,p->klm", H[c], H[d], H[kap], WT) for kap in range(abs(c - d), c + d + 1)
           if (c + d + kap) % 2 == 0}

    def V(P):
        q = np.sqrt((P ** 2).sum(-1))
        out = 0
        for kap, G in Gcd.items():
            U = radial_pot(sc, sd, kap, q) * 4 * math.pi / (2 * kap + 1)
            Y = cartv(kap, P) / q[None, :] ** kap
            out = out + np.einsum("klm,mp,p->klp", G, Y, U)
        return out

    rg, rw = np.polynomial.legendre.leggauss(70)
    rr = (rg + 1) * RMAX / 2
    rw = rw * RMAX / 2
    X = np.zeros((3, 2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * d + 1), complex)
    for r_, w_ in zip(rr, rw):
        P = r_ * PTS
        gV = grad(V, P)                                   # [k, l, p, u]
        pb = -1j * grad(sb.phi, P)                        # [j, p, u]
        pa = sa.phi(P) * (WT * w_ * r_ ** 2)[None, :]     # [i, p]
        for q, (u, v) in enumerate(ZXY):
            X[q] += np.einsum("ip,klp,jp->ijkl", pa, gV[..., u], pb[..., v], optimize=True) - \
                np.einsum("ip,klp,jp->ijkl", pa, gV[..., v], pb[..., u], optimize=True)
    return X


def formula_int(sa, sb, sc, sd, k1, k2):
    a, b, c, d = sa.l, sb.l, sc.l, sd.l
    k = k2
    if (c + d + k) % 2 or abs(k1 - k) > 1:
        return 0.0
    A, cc, B = coefs(k1, k, a, b)
    g, w = GL60
    rr, rw = np.polynomial.legendre.leggauss(90)
    r1s = (rr + 1) * RMAX / 2
    w1s = rw * RMAX / 2
    tot = 0.0
    for r1, w1 in zip(r1s, w1s):
        # r2 < r1 and r2 > r1
        lo = (g + 1) * r1 / 2
        wl = w * r1 / 2
        hi = r1 + (g + 1) * (RMAX - r1) / 2
        wh = w * (RMAX - r1) / 2
        rho = lambda r: sc.R(r) * sd.R(r) * r ** 2  # noqa: E731
        # r1 > r2: f = r2^k / r1^(k+1), f' = -(k+1) f / r1
        f_lo = lo ** k / r1 ** (k + 1)
        I_lo = np.sum(wl * rho(lo) * ((A * (-(k + 1) * f_lo / r1 * sb.R(r1) + cc * f_lo * sb.R(r1) / r1)
                                       + B * f_lo * sb.dR(r1)) / r1))
        f_hi = r1 ** k / hi ** (k + 1)
        I_hi = np.sum(wh * rho(hi) * ((A * (k * f_hi / r1 * sb.R(r1) + cc * f_hi * sb.R(r1) / r1)
                                       + B * f_hi * sb.dR(r1)) / r1))
        tot += w1 * sa.R(r1) * r1 ** 2 * (I_lo + I_hi)
    return phase(a, b, k) * E(k, c, d) * tot


def part2():
    print("== 2. integrated: the formula against grad V_cd (3D); the relation (ba|cd) of section 19.5 (f)")
    shells = [Shell(0, 0.8), Shell(1, 0.6), Shell(1, 1.2), Shell(2, 0.9)]
    rng = random.Random(4)
    quart = [q for q in itertools.product(range(len(shells)), repeat=4)
             if sum(shells[i].l for i in q) % 2 == 0 and shells[q[2]].l + shells[q[3]].l <= 3]
    quart = rng.sample(quart, 18) + [(1, 1, 0, 0), (1, 2, 1, 2), (3, 3, 1, 0), (0, 1, 1, 0)]
    worst = rest = rel = big = 0.0
    n = 0
    for q in quart:
        sa, sb, sc, sd = (shells[i] for i in q)
        x, r_ = reduce1(sa.l, sb.l, sc.l, sd.l, true_X(sa, sb, sc, sd))
        rest = max(rest, r_)
        for (k1, k2), v in x.items():
            f = formula_int(sa, sb, sc, sd, k1, k2)
            worst = max(worst, abs(v - f))
            big = max(big, abs(v))
            n += 1
        # the relation x(ba|cd) = -eta(k1; b, a) sqrt([a]/[b]) x(ab|cd), eta = (-1)^(l_a + l_b + k1)
        for k1 in range(abs(sa.l - sb.l), sa.l + sb.l + 1):
            for k2 in range(abs(sc.l - sd.l), sc.l + sd.l + 1):
                x1 = formula_int(sa, sb, sc, sd, k1, k2)
                x2 = formula_int(sb, sa, sc, sd, k1, k2)
                eta = (-1) ** (sa.l + sb.l + k1)
                rel = max(rel, abs(x2 + eta * math.sqrt((2 * sa.l + 1) / (2 * sb.l + 1)) * x1))
    ok(f"2. {len(quart)} quartets (s, p, p', d; Gaussian radial parts), {n} reduced integrals: formula = 3D route "
       f"{worst:.1e} (largest |x| {big:.3f}), rest {rest:.1e}", worst < 1e-6 and rest < 1e-6 and big > 0.01)
    ok(f"2. x(ba|cd) = -eta sqrt([a]/[b]) x(ab|cd) for the formula: {rel:.1e}", rel < 1e-9)


def main():
    part1()
    part2()
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
