#!/usr/bin/env python3
"""A closed core for the two-electron spin-orbit operator H_SO2 and the spin-spin operator H_SS (hexpr R42;
docs/SHELL_ENGINE.md section 19.5, item (i), and section 26, item 8). Checked, not proved: the orbital form (part 1)
is proved in Lean (LeanFS/SymCore.lean: core_so2, so2_core_g, core_ss); the atomic form (parts 4, 5) is not. numpy.

  1. determinants (definitions of section 19.5 (a)): 5 orbitals (2 core, 3 active), 1 to 3 active electrons, random
     g_u (antisymmetric in (pq), symmetric in (rs)) and d (symmetric in i, j and in the four index exchanges,
     traceless). H_SO2 = sum G_u(pq|rs) s_u(xy) delta(zw) a+_px a+_rz a_sw a_qy, G = g + 2 g^T, between states with the
     core filled = the active H_SO2 + the one-electron term with
        lam_core,u(p, q) = sum_k [2 g(pq|kk) - 3 g(pk|kq) - 3 g(kq|pk)];
     H_SS with the core filled = the active H_SS (nothing else, no energy).
  2. O(3): the exchange contraction of the couplings B^t is F(k1, k2, b; a)[1, c] B^t(1 b -> a) (section 24.6),
     l <= 3, both orders of the electrons (sign zeta(k1, k2, 1)).
  3. Gaussian shells: lam_core from the orbital integrals (3D route of check_atom_so2.py) reduced = the reduced form
        lam_core(a, b) = sum_c {2 [c] g^(1 0)(ab|cc) - 3 (E_c(a, b) + E_c(b, a))},  E_c(a, b) = sum F g^(k1 k2)(ac|cb);
     active p, core s; active d, core p; active d, core s.
  4. the closed form (*) of section 26, item 8: the coefficients of f_k' R_c, f_k R_c / r1, f_k R_c' summed over k1
     are (L + C - K)/2, 0, (C - L - K)/2 for l, l_c <= 6; the integrals of (*) = those of the sum over k1 (12 cases);
     the direct term 2 [c] g^(1 0)(ab|cc) = -2 [c] i sqrt(L) int P_a P_b r^-3 int_0^r P_c^2.
  5. the atomic form through determinants: the shells 1s, 2p (and 1s, 2p, 3p), Gaussian radial parts, g_u of every
     quartet from the formula of section 26, item 6 (check_atom_so2.formula_int) and the couplings; H_SO2 with 1s
     filled, 1 to 3 active electrons = the active H_SO2 + the one-electron term built from (*) alone
     (lam_u(p_i, q_j) = lam(a, b) B^t(1 l_b -> l_a)[u, j, i]).
     Observed (not used): E_c(a, b) = E_c(b, a) for 2p, 3p (Gaussian functions). Not general: for Slater functions
     the two differ, so both exchange terms are needed.
Controls: (1) the coefficients (1, 1), (3/2, -3/2), (1, 2) in place of (3/2, 3/2); d with a trace. (2) the opposite
sign of F. (4) the sign of K in (C - L - K)/2. (5) one exchange term, -3 E_c(a, b) in place of -3 (E_c(a, b) + E_c(b, a));
the direct term with the opposite sign.
Usage: python3 checks/check_core_rank.py   (about 25 seconds)
"""
import itertools
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "tools")]
import check_atom_so2 as C  # noqa: E402
from check_fois_atom import Breal  # noqa: E402
from lstrees import F as F2  # noqa: E402

rng = np.random.default_rng(42)
FAILS = []
S = np.array([[[0, .5], [.5, 0]], [[0, -.5j], [.5j, 0]], [[.5, 0], [0, -.5]]])     # s_x, s_y, s_z
SZXY = S[[2, 0, 1]]                                                                  # the order (z, x, y) of section 26


def check(name, ok, info=""):
    print(f"  {'ok  ' if ok else 'FAIL'} {name} {info}")
    if not ok:
        FAILS.append(name)


def FF(*x):
    """F(k1, k2, b; a)[K, c] of section 24.6, labels not doubled"""
    return float(F2(*[2 * y for y in x]))


def zeta(k1, k2, K):
    return (-1) ** (k1 + k2 - K)


def ranks(a, b, c):
    return [(k1, k2) for k1 in range(abs(a - c), a + c + 1) for k2 in range(abs(b - c), b + c + 1)
            if abs(k1 - k2) <= 1 <= k1 + k2]


# ---------------------------------------------------------------- determinants with the core filled
class Dets:
    """the states of N spin-orbitals with the first 2 ncore filled and 1 .. nmax other electrons; operators as
    contractions through the states with one or two electrons fewer"""

    def __init__(self, N, ncore, nmax):
        self.N = N
        core = (1 << 2 * ncore) - 1
        self.keep = [i for i in range(1 << N) if i & core == core and 1 <= bin(i).count("1") - 2 * ncore <= nmax]

    def an(self, p, st):
        if not st >> p & 1:
            return None
        return st ^ (1 << p), (-1) ** bin(st & ((1 << p) - 1)).count("1")

    def phi1(self):
        """Phi[m, J, p] = <m| a_p |J>"""
        mid, rows = {}, []
        for J, st in enumerate(self.keep):
            for p in range(self.N):
                r = self.an(p, st)
                if r:
                    rows.append((mid.setdefault(r[0], len(mid)), J, p, r[1]))
        out = np.zeros((len(mid), len(self.keep), self.N))
        for m, J, p, s in rows:
            out[m, J, p] = s
        return out

    def phi2(self):
        """Phi[m, J, b, d] = <m| a_d a_b |J>"""
        mid, rows = {}, []
        for J, st in enumerate(self.keep):
            for b in range(self.N):
                r = self.an(b, st)
                if not r:
                    continue
                for d in range(self.N):
                    r2 = self.an(d, r[0])
                    if r2:
                        rows.append((mid.setdefault(r2[0], len(mid)), J, b, d, r[1] * r2[1]))
        out = np.zeros((len(mid), len(self.keep), self.N, self.N))
        for m, J, b, d, s in rows:
            out[m, J, b, d] = s
        return out

    def two(self, V, mask):
        """sum over a, b, c, d in mask of V[a, b, c, d] <I| a+_a a+_c a_d a_b |J>"""
        P = self.P2 if hasattr(self, "P2") else self.__dict__.setdefault("P2", self.phi2())
        W = V * mask[:, None, None, None] * mask[None, :, None, None] * mask[None, None, :, None] * mask[None, None, None, :]
        return np.einsum("mIac,abcd,mJbd->IJ", P, W, P, optimize=True)

    def one(self, h, mask):
        P = self.P1 if hasattr(self, "P1") else self.__dict__.setdefault("P1", self.phi1())
        return np.einsum("mIp,pq,mJq->IJ", P, h * mask[:, None] * mask[None, :], P, optimize=True)


def so2_V(g, s):
    """V[(p x), (q y), (r z), (s w)] = G_u(pq|rs) s_u(xy) delta(zw), G = g + 2 g^T"""
    n = g.shape[1]
    G = g + 2 * g.transpose(0, 3, 4, 1, 2)
    return np.einsum("upqrs,uxy,zw->pxqyrzsw", G, s, np.eye(2)).reshape((2 * n,) * 4)


def ss_V(d, s):
    n = d.shape[2]
    return np.einsum("abpqrs,axy,bzw->pxqyrzsw", d, s, s).reshape((2 * n,) * 4)


def one_V(lam, s):
    n = lam.shape[1]
    return np.einsum("upq,uxy->pxqy", lam, s).reshape(2 * n, 2 * n)


# ---------------------------------------------------------------- 1
def part1():
    print("== 1. determinants: the orbital form (2 core, 3 active orbitals, 1 to 3 active electrons)")
    n, ncore = 5, 2
    g = rng.normal(size=(3, n, n, n, n))
    g = g - g.transpose(0, 2, 1, 3, 4)
    g = 1j * (g + g.transpose(0, 1, 2, 4, 3))
    d = rng.normal(size=(3, 3, n, n, n, n))
    for ax in ((1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5), (0, 1, 2, 3, 5, 4), (0, 1, 4, 5, 2, 3)):
        d = d + d.transpose(ax)
    dtr = d.copy()
    d = d - np.einsum("ab,ccpqrs->abpqrs", np.eye(3), d) / 3
    D = Dets(2 * n, ncore, 3)
    allm, act = np.ones(2 * n), np.r_[np.zeros(2 * ncore), np.ones(2 * (n - ncore))]
    V = so2_V(g, S)
    core = D.two(V, allm) - D.two(V, act)
    k = slice(0, ncore)

    def lam(c1, c2):
        return 2 * np.einsum("upqkk->upq", g[:, :, :, k, k]) - 2 * c1 * np.einsum("upkkq->upq", g[:, :, k, k, :]) \
            - 2 * c2 * np.einsum("ukqpk->upq", g[:, k, :, :, k])
    w = np.abs(core - D.one(one_V(lam(1.5, 1.5), S), act)).max()
    check(f"1. H_SO2, {len(D.keep)} states: full = active + lam_core, lam = 2 g(pq|kk) - 3 g(pk|kq) - 3 g(kq|pk)",
          w < 1e-12 and np.abs(core).max() > 1, f"({w:.1e}; core term {np.abs(core).max():.2f})")
    for tag, c1, c2 in (("1, 1", 1, 1), ("3/2, -3/2", 1.5, -1.5), ("1, 2", 1, 2)):
        x = np.abs(core - D.one(one_V(lam(c1, c2), S), act)).max()
        check(f"1. control, coefficients ({tag})", x > 0.1, f"({x:.2f})")
    Vs, Vt = ss_V(d, S), ss_V(dtr, S)
    w = np.abs(D.two(Vs, allm) - D.two(Vs, act)).max()
    x = np.abs(D.two(Vt, allm) - D.two(Vt, act)).max()
    check("1. H_SS: the core adds nothing (d traceless)", w < 1e-11 and np.abs(D.two(Vs, act)).max() > 1,
          f"({w:.1e} of {np.abs(D.two(Vs, act)).max():.2f})")
    check("1. control, d with a trace", x > 0.1, f"({x:.2f})")


# ---------------------------------------------------------------- 2
def part2(lm=3):
    print(f"== 2. O(3): the exchange contraction is F B^t, l <= {lm}")
    w = ctl = 0.0
    n = 0
    for a, b, c in itertools.product(range(lm + 1), repeat=3):
        if not abs(a - b) <= 1 <= a + b:
            continue
        Bt = Breal(1, b, a)
        for k1, k2 in ranks(a, b, c):
            f = FF(k1, k2, b, a, 1, c)
            T = np.einsum("xyq,xki,yjk->qji", Breal(k1, k2, 1), Breal(k1, c, a), Breal(k2, b, c))
            w = max(w, np.abs(T - f * Bt).max())
            ctl = max(ctl, np.abs(T + f * Bt).max())
            T = np.einsum("yxq,yjk,xki->qji", Breal(k2, k1, 1), Breal(k2, b, c), Breal(k1, c, a))
            w = max(w, np.abs(T - zeta(k1, k2, 1) * f * Bt).max())
            n += 2
    check(f"2. {n} contractions", w < 1e-12 and n > 300, f"({w:.1e})")
    check("2. control, the opposite sign of F", ctl > 0.1, f"({ctl:.2f})")


# ---------------------------------------------------------------- 3
def E_red(a, b, c):
    return sum(FF(k1, k2, b.l, a.l, 1, c.l) * C.formula_int(a, c, c, b, k1, k2) for k1, k2 in ranks(a.l, b.l, c.l))


def part3():
    print("== 3. Gaussian shells: lam_core from the orbital integrals (3D) = the reduced form")
    sh = [C.Shell(0, 2.0), C.Shell(1, 1.5), C.Shell(1, .6), C.Shell(1, .9), C.Shell(2, .9), C.Shell(2, .5)]

    def red(T, a, b):
        B = Breal(1, b, a)
        x = np.einsum("qji,qij->", B, T) / (2 * a + 1)
        return x, np.abs(T - x * B.transpose(0, 2, 1)).max()
    for ia, ib, ic in ((2, 3, 0), (4, 5, 1), (4, 5, 0)):
        a, b, c = sh[ia], sh[ib], sh[ic]
        dr = 2 * (2 * c.l + 1) * C.formula_int(a, b, c, c, 1, 0)
        o = [2 * np.einsum("qijkk->qij", C.true_X(a, b, c, c)) if c.l + c.l <= 3 else dr * Breal(1, b.l, a.l).transpose(0, 2, 1),
             -3 * np.einsum("qikkj->qij", C.true_X(a, c, c, b)), -3 * np.einsum("qkjik->qij", C.true_X(c, b, a, c))]
        x, r = red(sum(o), a.l, b.l)
        new = dr - 3 * (E_red(a, b, c) + E_red(b, a, c))
        check(f"3. active l = {a.l}, core l = {c.l}: lam_core {x.imag:+.9f}i", abs(x - new) < 1e-8 and r < 1e-8 and abs(x) > 0.01,
              f"(reduced form {new.imag:+.9f}i, {abs(x - new):.0e}; rest {r:.0e})")


# ---------------------------------------------------------------- 4
def closed_E(sa, sb, sc, v=None):
    """E_c(a, b) by the closed form (*)"""
    l, c = sa.l, sc.l
    L, Cc = l * (l + 1), c * (c + 1)
    g, w = C.GL60
    rr, rw = np.polynomial.legendre.leggauss(90)
    tot = 0.0
    for k in range(abs(l - c), l + c + 1, 2):
        K = k * (k + 1)
        u, vv = (L + Cc - K) / 2, (v or (lambda L, Cc, K: (Cc - L - K) / 2))(L, Cc, K)
        tj2 = C.rc(l, k, c) ** 2 / (2 * c + 1)
        for r1, w1 in zip((rr + 1) * C.RMAX / 2, rw * C.RMAX / 2):
            for lo, hi in ((0.0, r1), (r1, C.RMAX)):
                r2, w2 = lo + (g + 1) * (hi - lo) / 2, w * (hi - lo) / 2
                f = np.minimum(r1, r2) ** k / np.maximum(r1, r2) ** (k + 1)
                df = (k if lo else -(k + 1)) * f / r1
                tot += (2 * c + 1) * tj2 * w1 * sa.R(r1) * r1 * np.sum(
                    w2 * sc.R(r2) * sb.R(r2) * r2 ** 2 * (u * df * sc.R(r1) + vv * f * sc.dR(r1)))
    return 1j * tot / math.sqrt(L)


def closed_direct(sa, sb, sc):
    """g^(1 0)(ab|cc) = -i sqrt(L) int P_a P_b r^-3 int_0^r P_c^2"""
    rr, rw = np.polynomial.legendre.leggauss(90)
    g, gw = C.GL60
    t = sum(w1 * sa.R(r1) * sb.R(r1) / r1 * np.sum(gw * r1 / 2 * (sc.R((g + 1) * r1 / 2) * (g + 1) * r1 / 2) ** 2)
            for r1, w1 in zip((rr + 1) * C.RMAX / 2, rw * C.RMAX / 2))
    return -1j * math.sqrt(sa.l * (sa.l + 1)) * t


def lam_closed(sa, sb, cores, variant=""):
    """lam_core(a, b) of (*), l_a = l_b"""
    tot = 0.0
    for sc in cores:
        dr = 2 * (2 * sc.l + 1) * closed_direct(sa, sb, sc)
        ex = closed_E(sa, sb, sc) if variant == "one" else closed_E(sa, sb, sc) + closed_E(sb, sa, sc)
        tot += (-dr if variant == "direct" else dr) - 3 * ex
    return tot


def part4():
    print("== 4. the closed form (*)")
    worst, n = [0.0, 0.0, 0.0], 0
    for l, c in itertools.product(range(1, 7), range(0, 7)):
        L, Cc = l * (l + 1), c * (c + 1)
        for k in range(abs(l - c), l + c + 1, 2):
            K = k * (k + 1)
            tj2 = C.rc(l, k, c) ** 2 / (2 * c + 1)
            p = q = w = 0.0
            for k1 in (k - 1, k, k + 1):
                if k1 < abs(l - c) or k1 > l + c or not abs(k1 - k) <= 1 <= k1 + k:
                    continue
                A, cc, B = C.coefs(k1, k, l, c)
                pre = (C.phase(l, c, k) * C.E(k, c, l) / 1j).real * FF(k1, k, l, l, 1, c) * math.sqrt(L) / ((2 * c + 1) * tj2)
                p, q, w = p + pre * A, q + pre * A * cc, w + pre * B
            worst = [max(x, abs(y)) for x, y in zip(worst, (p - (L + Cc - K) / 2, q, w - (Cc - L - K) / 2))]
            n += 1
    check(f"4. {n} triples (l, l_c, k), l, l_c <= 6: the coefficients summed over k1", max(worst) < 1e-12 and n > 100,
          f"((L + C - K)/2 {worst[0]:.0e}, f R_c / r1 {worst[1]:.0e}, (C - L - K)/2 {worst[2]:.0e})")
    sh = [C.Shell(1, .6), C.Shell(1, .9), C.Shell(2, .9), C.Shell(2, .5)]
    co = [C.Shell(0, 2.0), C.Shell(1, 1.5), C.Shell(2, 1.1)]
    w = ctl = dr = 0.0
    for (a, b), c in itertools.product(((sh[0], sh[0]), (sh[0], sh[1]), (sh[2], sh[3]), (sh[3], sh[2])), co):
        e = E_red(a, b, c)
        w = max(w, abs(e - closed_E(a, b, c)))
        ctl = max(ctl, abs(e - closed_E(a, b, c, lambda L, Cc, K: (Cc - L + K) / 2)))
        dr = max(dr, abs(C.formula_int(a, b, c, c, 1, 0) - closed_direct(a, b, c)))
    check("4. 12 cases: E_c(a, b) of (*) = the sum over k1", w < 1e-10, f"({w:.0e})")
    check("4. 12 cases: the direct term", dr < 1e-10, f"({dr:.0e})")
    check("4. control, the sign of K", ctl > 1e-3, f"({ctl:.2f})")


# ---------------------------------------------------------------- 5
def atom_g(shells):
    """g_u(pq|rs) [3, n, n, n, n] (components z, x, y) of the shells, from formula_int and the couplings"""
    off = np.cumsum([0] + [2 * s.l + 1 for s in shells])
    n = off[-1]
    g = np.zeros((3, n, n, n, n), complex)
    for ia, ib, ic, id_ in itertools.product(range(len(shells)), repeat=4):
        a, b, c, d = (shells[i].l for i in (ia, ib, ic, id_))
        if (a + b + c + d) % 2:
            continue
        X = 0
        for k1 in range(abs(a - b), a + b + 1):
            for k2 in range(abs(c - d), c + d + 1):
                if not abs(k1 - k2) <= 1 <= k1 + k2:
                    continue
                x = C.formula_int(shells[ia], shells[ib], shells[ic], shells[id_], k1, k2)
                if x:
                    X = X + x * np.einsum("xyq,xji,ylk->qijkl", Breal(k1, k2, 1), Breal(k1, b, a), Breal(k2, d, c))
        g[:, off[ia]:off[ia + 1], off[ib]:off[ib + 1], off[ic]:off[ic + 1], off[id_]:off[id_ + 1]] = X
    return g, off


def part5():
    print("== 5. the atomic form (*) through determinants (1s filled; Gaussian 1s, 2p, 3p)")
    s1, p2, p3 = C.Shell(0, 2.0), C.Shell(1, .6), C.Shell(1, .9)
    for shells in ((s1, p2), (s1, p2, p3)):
        g, off = atom_g(shells)
        asym = max(np.abs(g + g.transpose(0, 2, 1, 3, 4)).max(), np.abs(g - g.transpose(0, 1, 2, 4, 3)).max())
        n = off[-1]
        D = Dets(2 * n, 1, 3 if len(shells) == 2 else 2)
        allm, act = np.ones(2 * n), np.r_[np.zeros(2), np.ones(2 * (n - 1))]
        V = so2_V(g, SZXY)
        core = D.two(V, allm) - D.two(V, act)
        res = {}
        for variant in ("", "one", "direct"):
            lam = np.zeros((3, n, n), complex)
            for ia, ib in itertools.product(range(1, len(shells)), repeat=2):
                a, b = shells[ia], shells[ib]
                lam[:, off[ia]:off[ia + 1], off[ib]:off[ib + 1]] = \
                    lam_closed(a, b, [s1], variant) * Breal(1, b.l, a.l).transpose(0, 2, 1)
            res[variant] = np.abs(core - D.one(one_V(lam, SZXY), act)).max()
        tag = " ".join("1s" if s.l == 0 else "p" for s in shells)
        check(f"5. shells {tag}, {len(D.keep)} states: full = active + (*)", res[""] < 1e-9 and np.abs(core).max() > 0.01,
              f"({res[''] :.1e}; core term {np.abs(core).max():.3f}; g antisymmetric in (pq), symmetric in (rs) {asym:.0e})")
        check(f"5. control ({tag}), one exchange term, -3 E_c(a, b)", res["one"] > 1e-3, f"({res['one']:.1e})")
        if len(shells) == 3:
            x = abs(closed_E(p2, p3, s1) - closed_E(p3, p2, s1))
            check(f"5. E_c(2p, 3p) = E_c(3p, 2p) {closed_E(p2, p3, s1).imag:+.9f}i (observed)", x < 1e-12, f"({x:.0e})")
        check(f"5. control ({tag}), the direct term with the opposite sign", res["direct"] > 1e-3, f"({res['direct']:.1e})")


def main():
    for p in (part1, part2, part3, part4, part5):
        p()
    print("FAILURES", len(FAILS), FAILS if FAILS else "")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
