#!/usr/bin/env python3
"""The first-order interacting space of section 18 for atoms, O(3) x SU(2) (docs/SHELL_ENGINE.md, sections 18 and 24;
hexpr's request R38, item 1). numpy.

Section 18 is linear algebra on the coefficients <Psi| O_I |Phi_i> of sections 4 to 6, which hold for LS.sysO3
(section 24, item 2). What is new for atoms: the group allows integrals X^kappa(ab; cd) that the Coulomb operator never
has. kappa = (L, parity) with parity (-1)^(l_a + l_b); the atomic X^kappa vanish unless l_a + l_b + kappa is even
(section 24, item 5: e^kappa(l_a, l_b) = 0 otherwise). Here, on determinants of |l m> x spin:

 1. every O_I (one reduced integral of section 5 set to 1, its images under the symmetries of section 5 with the
    signs s = (-1)^(l_a + l_b - L)) commutes with L_z, L_+, S_z, S_+ and is Hermitian: an O(3) x SU(2) scalar;
 2. the atomic Coulomb operator with random radial integrals R^k (section 24, item 5, every image) is the sum over the
    representatives with l_a + l_b + kappa even only ("natural" kappa); the others have coefficient 0;
 3. for the examples below, dim V(Psi_0) per occupation of the shells (section 18, item 2: rank of Q P_nu O_I Psi_0)
    with all representatives the group allows ("group") and with the natural ones only ("atom"); V_atom is contained
    in V_group, and Q H Psi_0 (atomic H, random radial integrals) lies in V_atom;
 4. one external electron (section 18, item 4): the dimension for one electron in an external shell is the same for
    two external shells of the same l; |N_space| = sqrt([Gamma_X] / ([gamma_e] [Gamma_0])) for O(3), l_e <= 3,
    L_0 <= 6 (9-Gamma entry of lfshell.nine_entry with the real couplings B^t of section 24, item 1).
Controls: O_I with the integrals of t in place of those of r do not span the Coulomb operator (2); a representative
with an unnatural kappa added to the atomic H moves Q H Psi_0 out of V_atom (3, where the dimensions differ).
Usage: python3 checks/check_fois_atom.py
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
from check_realbasis import B as Bt, U as Ut, cg  # noqa: E402
import lfshell as S  # noqa: E402

FAIL = []
TOL = 1e-9


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


_BC = {}


def Breal(l1, l2, L):
    """B^t(l1 l2 -> L) as an array [i, j, q] (real, section 24, item 1)."""
    k = (l1, l2, L)
    if k not in _BC:
        b = Bt(l1, l2, L)
        a = np.zeros((2 * l1 + 1, 2 * l2 + 1, 2 * L + 1))
        for (i, j, q), v in b.items():
            a[i, j, q] = v.real
        _BC[k] = a
    return _BC[k]


def Umat(l):
    """columns: the components of t in |l m>, rows m = -l .. l."""
    cols = Ut(l)
    return np.array([[c[m] for c in cols] for m in range(-l, l + 1)])


# ---------------------------------------------------------------- the shells and the operators of the integrals
class Atom:
    def __init__(self, ls):
        self.ls = list(ls)
        self.off = []
        n = 0
        for l in self.ls:
            self.off.append(n)
            n += 2 * l + 1
        self.no = n                        # spatial orbitals; spin-orbital u = 2 p + sigma (sigma 0 = alpha)
        self.U = np.zeros((n, n), dtype=complex)
        self.mval = np.zeros(n, dtype=int)
        self.shell = np.zeros(n, dtype=int)
        for a, l in enumerate(self.ls):
            o = self.off[a]
            self.U[o:o + 2 * l + 1, o:o + 2 * l + 1] = Umat(l)
            self.mval[o:o + 2 * l + 1] = list(range(-l, l + 1))
            self.shell[o:o + 2 * l + 1] = a

    def Ur(self):
        """columns: the components of r in |l m>; r = t / i^(l mod 2)."""
        ph = np.array([(1j ** (self.ls[self.shell[p]] % 2)).conjugate() for p in range(self.no)])
        return self.U * ph[None, :]

    def kappas(self, a, b, c, d):
        la, lb, lc, ld = (self.ls[x] for x in (a, b, c, d))
        if (la + lb - lc - ld) % 2:
            return []
        return [L for L in range(max(abs(la - lb), abs(lc - ld)), min(la + lb, lc + ld) + 1)]

    def s(self, a, b, L):
        return (-1) ** (self.ls[a] + self.ls[b] - L)

    def canon(self, a, b, c, d, L, s=None):
        """The representative of section 13 and the sign; (None, 0) if the integral vanishes by its symmetries."""
        s = s or self.s
        orbit = {}
        todo = [((a, b, c, d), 1)]
        while todo:
            x, sg = todo.pop()
            if x in orbit:
                if orbit[x] != sg:
                    return None, 0
                continue
            orbit[x] = sg
            p, q, r, t = x
            todo += [((r, t, p, q), sg), ((q, p, r, t), sg * s(p, q, L)), ((p, q, t, r), sg * s(r, t, L))]
        rep = max(orbit)
        return (rep + (L,)), orbit[rep]

    def reps(self, s=None):
        out = set()
        N = len(self.ls)
        for a, d in itertools.product(range(N), repeat=2):
            if self.ls[a] == self.ls[d]:
                out.add(("h", max(a, d), min(a, d)))
        for a, b, c, d in itertools.product(range(N), repeat=4):
            for L in self.kappas(a, b, c, d):
                rep, sg = self.canon(a, b, c, d, L, s)
                if rep is not None:
                    out.add(("X",) + rep)
        return sorted(out)

    def natural(self, I):
        if I[0] == "h":
            return True
        a, b = I[1], I[2]
        return (self.ls[a] + self.ls[b] + I[5]) % 2 == 0

    def tensors(self, weights, s=None, basis="r"):
        """h[p, q], g[p, q, r, s] (chemists' order) in the basis |l m>, for H = sum_I weights[I] O_I. Section 5 is for
        real orbitals: the integrals of O_I are those of r (section 24, item 1 (d)); basis="t" puts them on t instead
        (a control: that is not the atomic operator)."""
        N, n = len(self.ls), self.no
        h = np.zeros((n, n))
        g = np.zeros((n, n, n, n))
        sl = [slice(self.off[a], self.off[a] + 2 * self.ls[a] + 1) for a in range(N)]
        for a, d in itertools.product(range(N), repeat=2):
            w = weights.get(("h", max(a, d), min(a, d)), 0.0)
            if w and self.ls[a] == self.ls[d]:
                h[sl[a], sl[d]] += w * np.eye(2 * self.ls[a] + 1)
        for a, b, c, d in itertools.product(range(N), repeat=4):
            for L in self.kappas(a, b, c, d):
                rep, sg = self.canon(a, b, c, d, L, s)
                if rep is None:
                    continue
                w = weights.get(("X",) + rep, 0.0)
                if w:
                    B1 = Breal(self.ls[a], self.ls[b], L)
                    B2 = Breal(self.ls[c], self.ls[d], L)
                    g[sl[a], sl[b], sl[c], sl[d]] += w * sg * np.einsum("ijq,klq->ijkl", B1, B2)
        Uc = self.U if basis == "t" else self.Ur()
        hc = Uc @ h @ Uc.conj().T
        gc = np.einsum("pi,qj,rk,sl,ijkl->pqrs", Uc, Uc.conj(), Uc, Uc.conj(), g, optimize=True)
        return hc, gc

    def coulomb(self, R):
        """h = 0, the Coulomb tensor of section 24, item 5 in the real basis r, R[(a, b, c, d, k)] radial, symmetric."""
        N, n = len(self.ls), self.no
        g = np.zeros((n, n, n, n))
        for a, b, c, d in itertools.product(range(N), repeat=4):
            la, lb, lc, ld = (self.ls[x] for x in (a, b, c, d))
            for k in range(0, 8):
                if (la + lb + k) % 2 or (lc + ld + k) % 2 or k not in self.kappas(a, b, c, d):
                    continue
                key = (max(a, b), min(a, b), max(c, d), min(c, d))
                key = max(key, key[2:] + key[:2]) + (k,)
                e1 = math.sqrt((2 * la + 1) * (2 * lb + 1)) * cg(la, 0, lb, 0, k, 0) / (2 * k + 1)
                e2 = math.sqrt((2 * lc + 1) * (2 * ld + 1)) * cg(lc, 0, ld, 0, k, 0) / (2 * k + 1)
                phi = (-1) ** ((la % 2) * (lb % 2) + (lc % 2) * (ld % 2))
                X = phi * e1 * e2 * R[key]
                B1, B2 = Breal(la, lb, k), Breal(lc, ld, k)
                o = self.off
                g[o[a]:o[a] + 2 * la + 1, o[b]:o[b] + 2 * lb + 1, o[c]:o[c] + 2 * lc + 1, o[d]:o[d] + 2 * ld + 1] += \
                    X * np.einsum("ijq,klq->ijkl", B1, B2)
        Ur = self.Ur()
        return np.einsum("pi,qj,rk,sl,ijkl->pqrs", Ur, Ur.conj(), Ur, Ur.conj(), g, optimize=True)


# ---------------------------------------------------------------- second quantization on bit determinants
def sgn(det, u):
    return -1 if bin(det & ((1 << u) - 1)).count("1") % 2 else 1


def apply_ham(h, g, vec, tol=1e-14):
    """H = sum h_pq a+_p a_q + 1/2 sum g_pqrs a+_p a+_r a_s a_q (spin summed) on {det: coef}."""
    n = h.shape[0]
    out = {}
    one = [(p, q, h[p, q]) for p in range(n) for q in range(n) if abs(h[p, q]) > tol]
    nz = np.argwhere(np.abs(g) > tol)
    two = {}
    for p, q, r, s in nz:
        two.setdefault((q, s), []).append((p, r, g[p, q, r, s]))
    for det, c in vec.items():
        for p, q, v in one:
            for sg in (0, 1):
                uq, up = 2 * q + sg, 2 * p + sg
                if not det >> uq & 1:
                    continue
                d1 = det ^ (1 << uq)
                if d1 >> up & 1:
                    continue
                f = sgn(det, uq) * sgn(d1, up)
                d2 = d1 | (1 << up)
                out[d2] = out.get(d2, 0) + f * v * c
        for (q, s), lst in two.items():
            for sq, ss in itertools.product((0, 1), repeat=2):
                uq, us = 2 * q + sq, 2 * s + ss
                if not det >> uq & 1:
                    continue
                d1 = det ^ (1 << uq)
                if not d1 >> us & 1:
                    continue
                f1 = sgn(det, uq) * sgn(d1, us)
                d2 = d1 ^ (1 << us)
                for p, r, v in lst:
                    ur, up = 2 * r + ss, 2 * p + sq
                    if d2 >> ur & 1:
                        continue
                    d3 = d2 | (1 << ur)
                    if d3 >> up & 1:
                        continue
                    f = f1 * sgn(d2, ur) * sgn(d3, up)
                    d4 = d3 | (1 << up)
                    out[d4] = out.get(d4, 0) + 0.5 * f * v * c
    return {d: v for d, v in out.items() if abs(v) > 1e-12}


def lop(at, kind, vec):
    """L_z, L_+ (on |l m>), S_z, S_+ on {det: coef}."""
    out = {}
    for det, c in vec.items():
        for u in range(2 * at.no):
            if not det >> u & 1:
                continue
            p, sg = divmod(u, 2)
            l, m = at.ls[at.shell[p]], at.mval[p]
            if kind == "Lz":
                out[det] = out.get(det, 0) + m * c
                continue
            if kind == "Sz":
                out[det] = out.get(det, 0) + (0.5 - sg) * c
                continue
            if kind == "L+":
                if m == l:
                    continue
                v, w = 2 * (p + 1) + sg, math.sqrt(l * (l + 1) - m * (m + 1))
            else:
                if sg == 0:
                    continue
                v, w = 2 * p, 1.0
            d1 = det ^ (1 << u)
            if d1 >> v & 1:
                continue
            f = sgn(det, u) * sgn(d1, v)
            d2 = d1 | (1 << v)
            out[d2] = out.get(d2, 0) + f * w * c
    return {d: v for d, v in out.items() if abs(v) > 1e-13}


def diff(x, y):
    keys = set(x) | set(y)
    return max([abs(x.get(k, 0) - y.get(k, 0)) for k in keys] or [0.0])


def det_of(at, occ):
    """occ: [(shell, m, sigma)] -> bit determinant, sign +1 for the ascending order."""
    d = 0
    for a, m, sg in occ:
        p = at.off[a] + m + at.ls[a]
        d |= 1 << (2 * p + sg)
    return d


def occupation(at, det):
    occ = [0] * len(at.ls)
    for u in range(2 * at.no):
        if det >> u & 1:
            occ[at.shell[u // 2]] += 1
    return tuple(occ)


# ---------------------------------------------------------------- 1, 2
def part12():
    print("== 1. every O_I is an O(3) x SU(2) scalar; 2. the atomic Coulomb operator has natural kappa only")
    rng = random.Random(7)
    at = Atom([1, 2, 1])                   # p d p'
    reps = at.reps()
    nat = [I for I in reps if at.natural(I)]
    print(f"  shells p d p': {len(reps)} representatives, {len(nat)} natural")
    # a few random determinants of 3 electrons
    dets = [det_of(at, [(0, 1, 0), (1, -1, 1), (2, 0, 0)]), det_of(at, [(0, 0, 0), (0, 0, 1), (1, 2, 0)]),
            det_of(at, [(1, 1, 0), (1, 0, 0), (2, -1, 1)])]
    worst = 0.0
    for I in reps:
        hc, gc = at.tensors({I: 1.0})
        worst = max(worst, np.abs(hc - hc.conj().T).max(),
                    np.abs(gc - gc.transpose(1, 0, 3, 2).conj()).max())
        for d0 in dets:
            v = {d0: 1.0}
            Hv = apply_ham(hc, gc, v)
            for k in ("Lz", "L+", "Sz", "S+"):
                worst = max(worst, diff(apply_ham(hc, gc, lop(at, k, v)), lop(at, k, Hv)))
    ok(f"1. {len(reps)} O_I Hermitian and commute with L_z, L_+, S_z, S_+: {worst:.1e}", worst < 1e-10)
    # 2. Coulomb: projection on the O_I
    R = {}
    N = len(at.ls)
    for a, b, c, d in itertools.product(range(N), repeat=4):
        key = (max(a, b), min(a, b), max(c, d), min(c, d))
        key = max(key, key[2:] + key[:2])
        for k in range(8):
            R.setdefault(key + (k,), rng.uniform(-1, 1))
    gC = at.coulomb(R)
    # least squares of gC on the tensors of all representatives
    cols = []
    for I in reps:
        if I[0] == "h":
            continue
        cols.append(at.tensors({I: 1.0})[1].ravel())
    A = np.array(cols).T
    x, *_ = np.linalg.lstsq(A, gC.ravel(), rcond=None)
    res = np.abs(A @ x - gC.ravel()).max()
    xr = [I for I in reps if I[0] == "X"]
    un = max(abs(x[i]) for i, I in enumerate(xr) if not at.natural(I))
    nz = sum(1 for i, I in enumerate(xr) if at.natural(I) and abs(x[i]) > 1e-9)
    ok(f"2. Coulomb = sum of the O_I: residual {res:.1e}; unnatural coefficients at most {un:.1e}; "
       f"{nz} natural ones nonzero", res < 1e-10 and un < 1e-10)
    At = np.array([at.tensors({I: 1.0}, basis="t")[1].ravel() for I in xr]).T
    xt, *_ = np.linalg.lstsq(At, gC.ravel(), rcond=None)
    rt = np.abs(At @ xt - gC.ravel()).max()
    ok(f"control: O_I with the integrals of t in place of r do not give the Coulomb operator: residual {rt:.2f} "
       f"(must be > 0.1)", rt > 0.1)


# ---------------------------------------------------------------- 3, 4
EXAMPLES = [
    # name, shells l (lowest first), occupations of the reference, L, 2S, external shells.
    # The reference function Psi_0 is a random vector of the highest weight (M_L = L, M_S = S) of the term: when the
    # occupations have the term more than once it is a combination of CSFs, as a reference function of section 18.
    ("2p^2 3P; external 3p, 3d", [1, 1, 2], (2, 0, 0), 1, 2, (1, 2)),
    ("2p^2 3P; two external p shells", [1, 1, 1], (2, 0, 0), 1, 2, (1, 2)),
    ("2p 3p 4p 2D (all three open)", [1, 1, 1], (1, 1, 1), 2, 1, ()),
    ("2p 3p 4p 2P; external 3d", [1, 1, 1, 2], (1, 1, 1, 0), 1, 1, (3,)),
    ("2p^2 3p 2D; external 4p", [1, 1, 1], (2, 1, 0), 2, 1, (2,)),
    ("3d^2 3F; external 4s, 4p, 4d", [2, 0, 1, 2], (2, 0, 0, 0), 3, 2, (1, 2, 3)),
    ("3d 4s 3D; external 4d (hexpr's d, s, d)", [2, 0, 2], (1, 1, 0), 2, 2, (2,)),
    ("3d^2 4d 2F", [2, 2], (2, 1), 3, 1, ()),
]


def highest(at, occ, L, S2, rng):
    """A random vector of the highest weight of (L, S) on the determinants with the occupations occ."""
    nso = 2 * at.no
    n = sum(occ)
    dets = []
    for c in itertools.combinations(range(nso), n):
        d = sum(1 << u for u in c)
        if occupation(at, d) != tuple(occ):
            continue
        ml = sum(at.mval[u // 2] for u in c)
        ms2 = sum(1 - 2 * (u % 2) for u in c)
        if ml == L and ms2 == S2:
            dets.append(d)
    rows = {}
    cols = []
    for d in dets:
        col = {}
        for k in ("L+", "S+"):
            for e, v in lop(at, k, {d: 1.0}).items():
                col[(k, e)] = v
        cols.append(col)
    keys = sorted({k for c in cols for k in c}, key=str)
    idx = {k: i for i, k in enumerate(keys)}
    M = np.zeros((len(keys), len(dets)))
    for j, c in enumerate(cols):
        for k, v in c.items():
            M[idx[k], j] = v
    _, sv, vt = np.linalg.svd(M) if len(keys) else (None, np.zeros(0), np.eye(len(dets)))
    null = vt[int(np.sum(sv > 1e-10)):]
    if len(null) == 0:
        raise ValueError("no such term")
    w = null.T @ np.array([rng.uniform(0.5, 1.5) for _ in range(len(null))])
    return {d: complex(x) for d, x in zip(dets, w) if abs(x) > 1e-14}, len(null)


def space(at, psi0, ops):
    """{occupation: rank of Q P_nu O_I Psi_0 over the given operators} and the vectors."""
    vecs = []
    for w in ops:
        hc, gc = at.tensors(w)
        vecs.append(apply_ham(hc, gc, psi0))
    return vecs


def ranks(at, psi0, vecs):
    nrm = math.sqrt(sum(abs(c) ** 2 for c in psi0.values()))
    p0 = {d: c / nrm for d, c in psi0.items()}
    by = {}
    for j, v in enumerate(vecs):
        ov = sum(p0.get(d, 0).conjugate() * c for d, c in v.items())
        q = dict(v)
        for d, c in p0.items():
            q[d] = q.get(d, 0) - ov * c
        for d, c in q.items():
            if abs(c) > 1e-12:
                by.setdefault(occupation(at, d), {}).setdefault(d, {})[j] = c
    out = {}
    for occ, rows in by.items():
        M = np.zeros((len(rows), len(vecs)), dtype=complex)
        for i, (d, r) in enumerate(rows.items()):
            for j, c in r.items():
                M[i, j] = c
        out[occ] = (np.linalg.matrix_rank(M, tol=1e-9), M, list(rows))
    return out


def part3():
    print("== 3. dim V(Psi_0) per occupation: all representatives the group allows / natural kappa only")
    rng = random.Random(11)
    for name, ls, occ0, L, S2, ext in EXAMPLES:
        at = Atom(ls)
        psi0, mult = highest(at, occ0, L, S2, rng)
        reps = at.reps()
        nat = [I for I in reps if at.natural(I)]
        vg = space(at, psi0, [{I: 1.0} for I in reps])
        rg = ranks(at, psi0, vg)
        ra = ranks(at, psi0, [vg[i] for i, I in enumerate(reps) if at.natural(I)])
        tg = sum(x[0] for x in rg.values())
        ta = sum(x[0] for x in ra.values())
        print(f"  {name} (the term {mult} times): {len(reps)} representatives ({len(nat)} natural); "
              f"dim V group {tg}, atom {ta}")
        for occ in sorted(rg, reverse=True):
            a = ra.get(occ, (0,))[0]
            if a != rg[occ][0]:
                print(f"      occupations {occ}: group {rg[occ][0]}, atom {a}")
        # V_atom in V_group (same rows), Q H Psi_0 of the atomic H in V_atom
        sub = all(np.linalg.matrix_rank(np.hstack([rg[o][1], _cols(ra, o, rg[o][2])]), tol=1e-9) == rg[o][0]
                  for o in rg)
        ok(f"3. {name}: V_atom in V_group", sub and ta <= tg)
        R = {}
        N = len(ls)
        for a, b, c, d in itertools.product(range(N), repeat=4):
            key = (max(a, b), min(a, b), max(c, d), min(c, d))
            key = max(key, key[2:] + key[:2])
            for k in range(8):
                R.setdefault(key + (k,), rng.uniform(-1, 1))
        gC = at.coulomb(R)
        hr = np.zeros((at.no, at.no))
        for a, d in itertools.product(range(N), repeat=2):
            if ls[a] == ls[d]:
                x = rng.uniform(-1, 1) if a <= d else None
                if x is not None:
                    for i in range(2 * ls[a] + 1):
                        hr[at.off[a] + i, at.off[d] + i] = hr[at.off[d] + i, at.off[a] + i] = x
        hv = apply_ham(hr.astype(complex), gC, psi0)
        inside = _inside(at, psi0, hv, ra)
        ok(f"3. {name}: Q H Psi_0 (atomic H, random radial integrals) in V_atom", inside)
        if ta < tg:
            un = [I for I in reps if not at.natural(I)]
            hc, gc = at.tensors({I: rng.uniform(0.5, 1) for I in un})
            hv2 = {d: hv.get(d, 0) + c for d, c in apply_ham(hc, gc, psi0).items()}
            for d, c in hv.items():
                hv2.setdefault(d, c)
            ok(f"control: {name}: the unnatural kappa added to H leave V_atom", not _inside(at, psi0, hv2, ra))
        if len(ext) > 1 and ls[ext[0]] == ls[ext[1]]:
            # 4. one electron in either of two external shells of the same l: same dimensions
            pairs = []
            for o in rg:
                if o[ext[0]] == 1 and o[ext[1]] == 0:
                    o2 = list(o)
                    o2[ext[0]], o2[ext[1]] = 0, 1
                    pairs.append((rg[o][0], rg.get(tuple(o2), (0,))[0]))
            ok(f"4. {name}: one electron in the first or the second external p shell, the same dimensions {pairs}",
               pairs and all(x == y for x, y in pairs))


def _cols(ra, occ, rows):
    if occ not in ra:
        return np.zeros((len(rows), 0))
    _, M, rws = ra[occ]
    idx = {d: i for i, d in enumerate(rows)}
    out = np.zeros((len(rows), M.shape[1]), dtype=complex)
    for i, d in enumerate(rws):
        if d not in idx:
            return np.full((len(rows), 1), np.nan)
        out[idx[d]] = M[i]
    return out


def _inside(at, psi0, hv, ra):
    nrm = math.sqrt(sum(abs(c) ** 2 for c in psi0.values()))
    p0 = {d: c / nrm for d, c in psi0.items()}
    ov = sum(p0.get(d, 0).conjugate() * c for d, c in hv.items())
    q = dict(hv)
    for d, c in p0.items():
        q[d] = q.get(d, 0) - ov * c
    by = {}
    for d, c in q.items():
        if abs(c) > 1e-12:
            by.setdefault(occupation(at, d), {})[d] = c
    for occ, v in by.items():
        if occ not in ra:
            return False
        r, M, rows = ra[occ]
        idx = {d: i for i, d in enumerate(rows)}
        if any(d not in idx for d in v):
            return False
        y = np.zeros(len(rows), dtype=complex)
        for d, c in v.items():
            y[idx[d]] = c
        if np.linalg.matrix_rank(np.hstack([M, y[:, None]]), tol=1e-9) != r:
            return False
    return True


class TabO3:
    """SO(3) with the real couplings B^t, in the interface of lfshell.nine_entry (labels: l)."""

    def dim(self, l):
        return 2 * l + 1

    def cgs(self, a, b, c):
        if not abs(a - b) <= c <= a + b:
            return []
        B = Breal(a, b, c)
        return [[list(B[i, j]) for i in range(2 * a + 1) for j in range(2 * b + 1)]]


def part4_formula():
    print("== 4. |N_space| for O(3)")
    tab = TabO3()
    n, worst = 0, 0.0
    for le in range(4):
        for L0 in range(7):
            for Lx in range(abs(le - L0), le + L0 + 1):
                if Lx > 7:
                    continue
                ns = S.nine_entry(tab, le, le, 0, L0, L0, 0, L0, le, Lx)
                worst = max(worst, abs(abs(ns) - math.sqrt((2 * Lx + 1) / ((2 * le + 1) * (2 * L0 + 1)))))
                n += 1
    ok(f"4. |N_space| = sqrt([L_X] / ([l_e] [L_0])), {n} couplings: {worst:.1e}", worst < 1e-10)


def main():
    part12()
    part3()
    part4_formula()
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
