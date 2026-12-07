"""cfp tables (format `leanfs-table/1`, kind "cfp") of the spinor shells of the double groups (hexpr (b)): gamma^n,
gamma a spinor irrep of G* with Frobenius-Schur indicator -1 (a Kramers-degenerate set of spin-orbitals, d of them),
n = 0 .. d. Standard library only.

  * Orbitals: the basis of gamma in tables/lf/<G>_double.json; the time reversal T e_i = sum_j A_ji e_j (A of the
    table, A conj(A) = -1). The invariant antisymmetric form J = A^dag (rho^T J rho = J) gives the pair operator
    P+ = sum_(i<j) J_ij a+_i a+_j (LeanFS `Seniority` with beta = J), multiplied by i if needed so that T P+ T^-1 = P+.
  * States [v, Gamma, tau]: seniority v (primitive: P psi = 0 at n = v), irrep Gamma of G* (all components, the basis
    of the table), copy tau; the copies by the rule of tools/gen_groups.py (projections of the determinants in order),
    then put in real form under the time reversal when Gamma has one (T |Gamma k> = sum_l A^Gamma_lk |Gamma l>: the
    copies are the fixed points of the antilinear map w -> (T w) (A^Gamma)^-1, orthonormalized in the real inner
    product, each with a real sign making its first coefficient of modulus > 1e-8 have a positive real part, or a
    positive imaginary part); n = v + 2k: (P+)^k normalized with a positive factor (`QuasiSpinNorm`).
  * cfp: <child k| a+_i |parent k0> = sum_r conj(B_r[(k0, i), k]) R_r (conj(B) = <k0 i|k>, the coupling coefficient
    read as a bra; for real couplings as in tools/gen_shells.py the same formula), B_r the couplings
    Gamma0 x gamma -> Gamma of the table (real form where the three irreps have a time reversal); so the sum over the parents and r of |R_r|^2 is
    n. With states and couplings in real form the R_r are real.
Usage: python tools/gen_spinor_shells.py [G:irrep ...]   (writes tables/lf/spinorshell_<G>_<irrep>.json)
"""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_shells as GS  # noqa: E402

SHELLS = ["Cinfv:E1/2", "Cinfv:E3/2", "C2v:E1/2", "C3v:E1/2", "C4v:E1/2", "C4v:E3/2", "D3h:E1/2", "D3h:E3/2",
          "D3h:E5/2", "C6v:E1/2", "C6v:E3/2", "C6v:E5/2", "D2d:E1/2", "D2d:E3/2", "Td:E1/2", "Td:E5/2", "Td:G3/2",
          "O:E1/2", "O:E5/2", "O:G3/2", "I:E1/2", "I:E7/2", "I:G3/2", "I:I5/2"]


def cdot(a, b):
    return sum(complex(v).conjugate() * b.get(k, 0) for k, v in a.items())


def caxpy(y, a, x):
    out = dict(y)
    for k, v in x.items():
        out[k] = out.get(k, 0) + a * v
    return {k: v for k, v in out.items() if abs(v) > 1e-14}


def cnorm(a):
    return math.sqrt(sum(abs(v) ** 2 for v in a.values()))


class SpinorShell:
    def __init__(self, group, gamma):
        self.group, self.gamma = group, gamma
        self.t = L.load(os.path.join(ROOT, "tables", "lf", f"{group}_double.json"))
        r = self.t["_irrep"][gamma]
        assert r["fs"] == -1 and r["T"] is not None, "the shell must be a spinor irrep with fs = -1"
        self.rho = r["matrices"]
        self.A = r["T"]
        self.d = d = r["dim"]
        self.n_el = len(self.rho)
        self.subsets = {k: list(itertools.combinations(range(d), k)) for k in range(d + 1)}
        self.minor = [self.minors(M) for M in self.rho]
        self.minorA = self.minors(self.A)

    def minors(self, M):
        mk = {}
        for k in range(self.d + 1):
            for rows in self.subsets[k]:
                for cols in self.subsets[k]:
                    mk[(rows, cols)] = cdet([[M[i][j] for j in cols] for i in rows])
        return mk

    def act_minors(self, mk, vec, n, conj=False):
        out = {}
        for det_, c in vec.items():
            if conj:
                c = complex(c).conjugate()
            for d2 in self.subsets[n]:
                a = mk[(d2, det_)]
                if abs(a) > 1e-15:
                    out[d2] = out.get(d2, 0) + c * a
        return {k: v for k, v in out.items() if abs(v) > 1e-14}

    def act(self, g, vec, n):
        return self.act_minors(self.minor[g], vec, n)

    def T(self, vec, n):
        return self.act_minors(self.minorA, vec, n, conj=True)

    def proj(self, z, k, l, vec, n):
        rz = self.t["_irrep"][z]["matrices"]
        dz = self.t["_irrep"][z]["dim"]
        out = {}
        for g in range(self.n_el):
            c = complex(rz[g][k][l]).conjugate()
            if abs(c) < 1e-15:
                continue
            for key, v in self.act(g, vec, n).items():
                out[key] = out.get(key, 0) + c * v
        return {key: dz * v / self.n_el for key, v in out.items() if abs(v) > 1e-14}


def cdet(M):
    n = len(M)
    if n == 0:
        return 1.0
    M = [list(map(complex, row)) for row in M]
    s = 1.0 + 0j
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c]))
        if abs(M[p][c]) < 1e-15:
            return 0j
        if p != c:
            M[c], M[p] = M[p], M[c]
            s = -s
        s *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return s


def cre(i, det_):
    if i in det_:
        return None
    return (-1) ** sum(1 for x in det_ if x < i), tuple(sorted(det_ + (i,)))


def ann(i, det_):
    if i not in det_:
        return None
    return (-1) ** sum(1 for x in det_ if x < i), tuple(x for x in det_ if x != i)


def apply_terms(terms, vec):
    out = {}
    for coef, ops in terms:
        for det_, c in vec.items():
            cur, s, ok = det_, coef * c, True
            for kind, i in reversed(ops):
                r = (cre if kind == "c" else ann)(i, cur)
                if r is None:
                    ok = False
                    break
                s *= r[0]
                cur = r[1]
            if ok:
                out[cur] = out.get(cur, 0) + s
    return {k: v for k, v in out.items() if abs(v) > 1e-14}


def first_sign(comps):
    for k in sorted(comps):
        for key in sorted(comps[k]):
            v = complex(comps[k][key])
            if abs(v) > 1e-8:
                if abs(v.real) > 1e-8:
                    return 1 if v.real > 0 else -1
                return 1 if v.imag > 0 else -1
    return 1


def build(group, gamma, strict=True):
    sh = SpinorShell(group, gamma)
    d = sh.d
    J = L.dag(sh.A)
    Pp = [(J[i][j], [("c", i), ("c", j)]) for i in range(d) for j in range(i + 1, d) if abs(J[i][j]) > 1e-14]
    # T P+ T^-1 = c P+ on the vacuum: compare T(P+|0>) with P+|0>
    v0 = {(): 1.0}
    p1 = apply_terms(Pp, v0)
    tp1 = sh.T(p1, 2)
    c = cdot(p1, tp1) / cdot(p1, p1)
    if abs(c - 1) > 1e-9:
        assert abs(c + 1) < 1e-9, c
        Pp = [(1j * a, ops) for a, ops in Pp]
    Pm = [(complex(a).conjugate(), [("a", ops[1][1]), ("a", ops[0][1])]) for a, ops in Pp]   # adjoint
    irr = sh.t["irreps"]
    states = {}
    prim = []
    for v in range(0, d // 2 + 1):
        dets = sh.subsets[v]
        cols = [apply_terms(Pm, {x: 1.0}) for x in dets]
        keys = sorted({k for col in cols for k in col})
        # nullspace of the complex matrix rows: use the real form [Re; Im] of the conditions
        rows = []
        for k in keys:
            rows.append([complex(col.get(k, 0)).real for col in cols] + [-complex(col.get(k, 0)).imag for col in cols])
            rows.append([complex(col.get(k, 0)).imag for col in cols] + [complex(col.get(k, 0)).real for col in cols])
        n = len(dets)
        if rows:
            K = GS.nullspace(rows, 2 * n)
            vecs = [[complex(x[i], x[n + i]) for i in range(n)] for x in K]
        else:
            vecs = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        # complex orthonormal basis of the primitive space
        basis = []
        for w in vecs:
            w = {dets[i]: x for i, x in enumerate(w) if abs(x) > 1e-14}
            for u in basis:
                w = caxpy(w, -cdot(u, w), u)
            nw = cnorm(w)
            if nw > 1e-8:
                basis.append({k: x / nw for k, x in w.items()})

        def piK(cvec):
            out = {}
            for u in basis:
                out = caxpy(out, cdot(u, cvec), u)
            return out
        for z in irr:
            lab, dz = z["label"], z["dim"]
            firsts, copies = [], []
            for x in dets:
                w = sh.proj(lab, 0, 0, piK({x: 1.0}), v)
                for f in firsts:
                    w = caxpy(w, -cdot(f, w), f)
                nw = cnorm(w)
                if nw > 1e-7:
                    w = {k: a / nw for k, a in w.items()}
                    firsts.append(w)
                    comps = {0: w}
                    for k in range(1, dz):
                        comps[k] = sh.proj(lab, k, 0, w, v)
                    copies.append(comps)
            if not copies:
                continue
            Az = z["T"]
            if Az is not None:
                Azi = L.dag(Az)

                def tau(comps):
                    Tw = {k: sh.T(comps[k], v) for k in range(dz)}
                    out = {}
                    for l in range(dz):
                        acc = {}
                        for k in range(dz):
                            if abs(Azi[k][l]) > 1e-15:
                                acc = caxpy(acc, Azi[k][l], Tw[k])
                        out[l] = acc
                    return out
                cands = []
                for cp in copies:
                    tc = tau(cp)
                    cands.append({k: caxpy(cp[k], 1, tc[k]) for k in range(dz)})
                    cands.append({k: {q: 1j * a for q, a in caxpy(cp[k], -1, tc[k]).items()} for k in range(dz)})
                rip = lambda P, Q: sum(cdot(P[k], Q[k]).real for k in range(dz)) / dz
                out = []
                for C in cands:
                    for U in out:
                        cc = rip(U, C)
                        C = {k: caxpy(C[k], -cc, U[k]) for k in range(dz)}
                    nn = math.sqrt(max(rip(C, C), 0))
                    if nn > 1e-6 and len(out) < len(copies):
                        out.append({k: {q: a / nn for q, a in C[k].items()} for k in range(dz)})
                assert len(out) == len(copies), (group, gamma, lab, v)
                copies = []
                for C in out:
                    s = first_sign(C)
                    copies.append({k: {q: s * a for q, a in C[k].items()} for k in range(dz)})
            for t_, cp in enumerate(copies):
                prim.append(((v, lab, t_), cp))
    for lab, comps in prim:
        v = lab[0]
        cur, n = comps, v
        while True:
            states.setdefault(n, []).append((lab, cur))
            nxt = {k: apply_terms(Pp, vec) for k, vec in cur.items()}
            nn = cnorm(nxt[0])
            if nn < 1e-9:
                break
            cur = {k: {q: a / nn for q, a in vec.items()} for k, vec in nxt.items()}
            n += 2
    order = [r["label"] for r in irr]
    for n in states:
        states[n].sort(key=lambda s: (s[0][0], order.index(s[0][1]), s[0][2]))
    dims = {r["label"]: r["dim"] for r in irr}
    for n in range(d + 1):
        tot = sum(dims[lab[1]] for lab, _ in states.get(n, []))
        assert tot == math.comb(d, n), (group, gamma, n, tot)
    cg = sh.t["_cg"]
    cfp, worst, worst_im = [], 0.0, 0.0
    for n in range(1, d + 1):
        for clab, cc in states[n]:
            dG = dims[clab[1]]
            tot = 0.0
            for plab, pc in states[n - 1]:
                Bs = cg.get((plab[1], gamma, clab[1]), [])
                if not Bs:
                    continue
                dG0 = dims[plab[1]]
                me = {}
                for k0 in range(dG0):
                    for i in range(d):
                        img = apply_terms([(1.0, [("c", i)])], pc[k0])
                        for k in range(dG):
                            me[(k, k0, i)] = cdot(cc[k], img)
                Rs = [sum(complex(B[k0 * d + i][k]) * me[(k, k0, i)]
                          for k in range(dG) for k0 in range(dG0) for i in range(d)) / dG for B in Bs]
                for (k, k0, i), val in me.items():
                    rec = sum(complex(B[k0 * d + i][k]).conjugate() * R for B, R in zip(Bs, Rs))
                    worst = max(worst, abs(rec - val))
                for r, R in enumerate(Rs):
                    tot += abs(R) ** 2
                    if abs(R) > 1e-12:
                        worst_im = max(worst_im, abs(R.imag))
                        cfp.append({"n": n, "child": list(clab), "parent": list(plab), "r": r,
                                    "value": L.enc_num(R), "value_ssq": L.ssq(R) if abs(R.imag) < 1e-10 else None})
            if strict:
                assert abs(tot - n) < 1e-8, (group, gamma, n, clab, tot)
    if not strict:
        return sh, states
    assert worst < 1e-9, (group, gamma, worst)
    st = {str(n): [list(lab) for lab, _ in states[n]] for n in sorted(states)}
    t = {"format": L.FORMAT, "kind": "cfp", "name": f"{group}* {gamma} spinor shell",
         "description": f"cfp of the spinor shell {gamma}^n (n = 0..{d}) of {group}*; states [v, Gamma, tau]",
         "convention": __doc__.split("Usage:")[0].strip(), "generator": "tools/gen_spinor_shells.py",
         "lean": ["Seniority", "QuasiSpin", "QuasiSpinNorm", "ShellQS", "Kramers", "OStarU", "OStarON", "IStarON",
                  "GramMult", "Holes"],
         "shell": {"group": group + "*", "table": f"{group}_double.json", "orbital": gamma, "dim": d,
                   "spin": None},
         "labels": ["v", "Gamma", "tau"], "states": st, "cfp": cfp,
         "checks": {"reconstruction_max_error": worst, "max_imaginary_part": worst_im}}
    return t


def main(args):
    for s in args or SHELLS:
        g, x = s.split(":", 1)
        t = build(g, x)
        fn = x.replace("/", "_")
        path = os.path.join(ROOT, "tables", "lf", f"spinorshell_{g}_{fn}.json")
        L.dump(t, path)
        nst = sum(len(v) for v in t["states"].values())
        print(f"{g}* {x}: d = {t['shell']['dim']}, {nst} state labels, {len(t['cfp'])} cfp, reconstruction "
              f"{t['checks']['reconstruction_max_error']:.1e}, imaginary {t['checks']['max_imaginary_part']:.1e}")


if __name__ == "__main__":
    main(sys.argv[1:])
