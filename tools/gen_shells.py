"""cfp tables (format `leanfs-table/1`, kind "cfp") of the molecular shells gamma^n, gamma a real irrep of a point
group (a degenerate set of real spatial orbitals) times spin 1/2, n = 0 .. 2 dim gamma. Standard library only.

States. The Fock space of the 2d spin-orbitals (i, sigma), i = 1..d the basis of gamma in tables/lf/<group>.json.
A state is labelled (v, 2S, Gamma, tau): seniority v, spin S (stored with M_S = S), irrep Gamma (all components
k, in the basis of the table), tau the copy. With the pair operators P+ = sum_i a+_(i up) a+_(i down) (invariant: the
orbitals are real, rho orthogonal) and P = its adjoint:
  * n = v: the states with P psi = 0 and S+ psi = 0 (LeanFS `Seniority`, `QuasiSpin`: the primitive vectors), split
    by Gamma; the copies tau by the rule of the couplings (tools/gen_groups.py): w = P^Gamma_00 (Pi c) for the
    determinants c in order (Pi the projection onto the primitive space), Gram-Schmidt, components P^Gamma_k0 w;
  * n = v + 2k: (P+)^k of the n = v state, normalized with a positive factor (the quasi-spin multiplet,
    `QuasiSpinNorm`, `HoweSenHole`: positive normalized conventions for all n, also above half).
Determinants: a+_(u1) .. a+_(up) a+_(d1) .. a+_(dq) |0> with the up orbitals before the down ones, each set ascending.
cfp. The reduced elements R_r of a+ (the tensor gamma x 1/2) between the child (n, v, S, Gamma, tau) and the parent
(n-1, v0, S0, Gamma0, tau0):
  <child k, M=S| a+_(i sigma) |parent k0, M0> = <S0 M0 1/2 sigma | S S> sum_r B_r[(k0, i), k] R_r,
B_r the couplings Gamma0 x gamma -> Gamma of the group table (rows k0 * d + i) and the Condon-Shortley spin coupling;
so sum over the parents and r of R_r^2 = n for every child (checked here). The parity of a state of a shell of a group
G x C_i is the parity of gamma to the power n.
Usage: python tools/gen_shells.py [group:irrep ...]   (writes tables/lf/shell_<group>_<irrep>.json)
"""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402

SHELLS = ["Cinfv:Pi", "Cinfv:Delta", "Cinfv:Phi", "C3v:E", "C4v:E", "C6v:E1", "C6v:E2", "D3h:E'", 'D3h:E"',
          "D2d:E", "Td:E", "Td:T2", "O:E", "O:T1", "O:T2", "I:T1", "I:T2", "I:G", "I:H"]
# shells with irrational squares: no fraction may be guessed from a float, tools/hpshell.py gives the exact strings
HP_SHELLS = ("I:G", "I:H")
ONE = 1.0                                 # hpshell.py runs this file on its own numbers, through ONE and re_


def re_(x):
    return complex(x).real


def popcount(x):
    return bin(x).count("1")


class Shell:
    def __init__(self, group, gamma):
        self.group, self.gamma = group, gamma
        self.t = L.load(os.path.join(ROOT, "tables", "lf", f"{group}.json"))
        r = self.t["_irrep"][gamma]
        assert r["real"] and r["fs"] == 1, "the shell must be a real irrep"
        self.rho = [[[v.real if isinstance(v, complex) else v for v in row] for row in M] for M in r["matrices"]]
        self.d = r["dim"]
        self.n_el = len(self.rho)
        self.irr = [x for x in self.t["irreps"] if x["real"]]
        # minors of each element on each subset of orbitals
        d = self.d
        self.subsets = {k: list(itertools.combinations(range(d), k)) for k in range(d + 1)}
        self.minor = []
        for M in self.rho:
            mk = {}
            for k in range(d + 1):
                for rows in self.subsets[k]:
                    for cols in self.subsets[k]:
                        mk[(rows, cols)] = det([[M[i][j] for j in cols] for i in rows])
            self.minor.append(mk)

    # determinants: (up tuple, down tuple)
    def sector(self, nu, nd):
        return [(u, w) for u in self.subsets[nu] for w in self.subsets[nd]]

    def act(self, g, vec, nu, nd):
        """g on a vector {det: coef} of the sector (nu, nd)."""
        out = {}
        mk = self.minor[g]
        for (u, w), c in vec.items():
            for u2 in self.subsets[nu]:
                a = mk[(u2, u)]
                if abs(a) < 1e-15:
                    continue
                for w2 in self.subsets[nd]:
                    b = mk[(w2, w)]
                    if abs(b) < 1e-15:
                        continue
                    out[(u2, w2)] = out.get((u2, w2), 0.0) + c * a * b
        return out

    def proj(self, z, k, l, vec, nu, nd):
        """P^z_kl vec = (d_z/|G|) sum_g rho_z(g)_kl g vec."""
        rz = self.t["_irrep"][z]["matrices"]
        dz = self.t["_irrep"][z]["dim"]
        out = {}
        for g in range(self.n_el):
            c = rz[g][k][l]
            c = c.real if isinstance(c, complex) else c
            if abs(c) < 1e-15:
                continue
            for key, v in self.act(g, vec, nu, nd).items():
                out[key] = out.get(key, 0.0) + c * v
        return {key: dz * v / self.n_el for key, v in out.items() if abs(v) > 1e-14}


def det(M):
    n = len(M)
    if n == 0:
        return 1.0
    M = [row[:] for row in M]
    s = 1.0
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c]))
        if abs(M[p][c]) < 1e-15:
            return 0.0
        if p != c:
            M[c], M[p] = M[p], M[c]
            s = -s
        s *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return s


# ---------------------------------------------------------------- second quantization on determinants
def create(d, i, sigma, det_):
    """a+_(i sigma) on a determinant: (sign, new det) or None."""
    u, w = det_
    if sigma == 0:
        if i in u:
            return None
        sign = (-1) ** sum(1 for x in u if x < i)
        return sign, (tuple(sorted(u + (i,))), w)
    if i in w:
        return None
    sign = (-1) ** (len(u) + sum(1 for x in w if x < i))
    return sign, (u, tuple(sorted(w + (i,))))


def annihilate(d, i, sigma, det_):
    u, w = det_
    if sigma == 0:
        if i not in u:
            return None
        sign = (-1) ** sum(1 for x in u if x < i)
        return sign, (tuple(x for x in u if x != i), w)
    if i not in w:
        return None
    sign = (-1) ** (len(u) + sum(1 for x in w if x < i))
    return sign, (u, tuple(x for x in w if x != i))


def apply_op(terms, vec):
    """terms: list of (coef, [(kind, i, sigma), ...]) applied right to left; kind 'c' or 'a'."""
    out = {}
    for coef, ops in terms:
        for det_, c in vec.items():
            cur, s = det_, coef * c
            ok = True
            for kind, i, sg in reversed(ops):
                r = (create if kind == "c" else annihilate)(None, i, sg, cur)
                if r is None:
                    ok = False
                    break
                s *= r[0]
                cur = r[1]
            if ok:
                out[cur] = out.get(cur, 0.0) + s
    return {k: v for k, v in out.items() if abs(v) > 1e-14}


def dot(a, b):
    return sum(v * b.get(k, 0.0) for k, v in a.items())


def scale(a, c):
    return {k: c * v for k, v in a.items()}


def axpy(y, a, x):
    out = dict(y)
    for k, v in x.items():
        out[k] = out.get(k, 0.0) + a * v
    return {k: v for k, v in out.items() if abs(v) > 1e-14}


def norm(a):
    return math.sqrt(dot(a, a))


def nullspace(rows, n):
    """Orthonormal basis (lists) of {x in R^n: rows x = 0}."""
    A = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = None
        for i in range(r, len(A)):
            if abs(A[i][c]) > 1e-10:
                p = i
                break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and abs(A[i][c]) > 1e-15:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == len(A):
            break
    free = [c for c in range(n) if c not in piv]
    vecs = []
    for f in free:
        x = [0.0] * n
        x[f] = 1.0
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        vecs.append(x)
    out = []
    for v in vecs:
        w = v[:]
        for u in out:
            c = sum(a * b for a, b in zip(u, w))
            w = [b - c * a for a, b in zip(u, w)]
        nv = math.sqrt(sum(a * a for a in w))
        if nv > 1e-10:
            out.append([a / nv for a in w])
    return out


def spin_cg_top(S2, S02):
    """<S0 S0 1/2 sigma | S S> (doubled spins) with sigma = +1/2 if S0 = S - 1/2, -1/2 if S0 = S + 1/2."""
    if S02 == S2 - 1:
        return 1.0, 0
    assert S02 == S2 + 1          # <S+1/2, S+1/2; 1/2, -1/2 | S S> = sqrt((2S+1)/(2S+2)) (Condon-Shortley)
    return math.sqrt((S2 + 1) / (S2 + 2)), 1


# ---------------------------------------------------------------- the shell
def build(group, gamma, with_states=False):
    sh = Shell(group, gamma)
    d = sh.d
    Pp = [(1.0, [("c", i, 0), ("c", i, 1)]) for i in range(d)]           # a+_up a+_down
    Pm = [(1.0, [("a", i, 1), ("a", i, 0)]) for i in range(d)]           # its adjoint
    Sp = [(1.0, [("c", i, 0), ("a", i, 1)]) for i in range(d)]
    states = {}          # n -> list of (label, {k: vec}, (nu, nd))
    prim = {}            # (v, 2S) -> list of (label, comps)
    for v in range(0, d + 1):
        for S2 in range(v % 2, v + 1, 2):
            nu, nd = (v + S2) // 2, (v - S2) // 2
            if nu > d or nd > d:
                continue
            dets = sh.sector(nu, nd)
            idx = {x: k for k, x in enumerate(dets)}
            rows = []
            for x in dets:
                pass
            # rows of S+ and P: the coordinates of S+ e_j, P e_j
            colsS = [apply_op(Sp, {x: ONE}) for x in dets]
            colsP = [apply_op(Pm, {x: ONE}) for x in dets]
            keysS = sorted({k for c in colsS for k in c})
            keysP = sorted({k for c in colsP for k in c})
            rows = [[c.get(k, 0.0) for c in colsS] for k in keysS] + [[c.get(k, 0.0) for c in colsP] for k in keysP]
            K = nullspace(rows, len(dets)) if rows else [[1.0 if i == j else 0.0 for j in range(len(dets))]
                                                        for i in range(len(dets))]
            if not K:
                continue
            Kv = [{dets[j]: x for j, x in enumerate(vec) if abs(x) > 1e-14} for vec in K]

            def piK(c):
                out = {}
                for kv in Kv:
                    out = axpy(out, dot(kv, c), kv)
                return out
            for z in sh.irr:
                lab = z["label"]
                dz = z["dim"]
                m = 0
                # multiplicity from characters on the primitive space
                firsts = []
                comps_all = []
                for x in dets:
                    w = sh.proj(lab, 0, 0, piK({x: 1.0}), nu, nd)
                    for f in firsts:
                        w = axpy(w, -dot(f, w), f)
                    nw = norm(w)
                    if nw > 1e-7:
                        w = scale(w, 1 / nw)
                        firsts.append(w)
                        comps = {0: w}
                        for k in range(1, dz):
                            comps[k] = sh.proj(lab, k, 0, w, nu, nd)
                        comps_all.append(comps)
                for tau, comps in enumerate(comps_all):
                    prim.setdefault((v, S2), []).append(((v, S2, lab, tau), comps))
    # all n by P+
    for (v, S2), lst in prim.items():
        for label, comps in lst:
            nu, nd = (v + S2) // 2, (v - S2) // 2
            cur = comps
            n = v
            while True:
                states.setdefault(n, []).append((label, cur, (nu, nd)))
                nxt = {k: apply_op(Pp, vec) for k, vec in cur.items()}
                nn = norm(nxt[0])
                if nn < 1e-9:
                    break
                cur = {k: scale(vec, 1 / nn) for k, vec in nxt.items()}
                nu, nd, n = nu + 1, nd + 1, n + 2
    for n in states:
        states[n].sort(key=lambda s: (s[0][0], s[0][1], [r["label"] for r in sh.irr].index(s[0][2]), s[0][3]))
    # check: dimensions
    for n in range(2 * d + 1):
        tot = sum(sh.t["_irrep"][lab[2]]["dim"] * (lab[1] + 1) for lab, _, _ in states.get(n, []))
        assert tot == math.comb(2 * d, n), (group, gamma, n, tot, math.comb(2 * d, n))
    # cfp
    cg = sh.t["_cg"]
    cfp = []
    ssq = (lambda R: None) if f"{group}:{gamma}" in HP_SHELLS else L.ssq
    worst = 0.0
    for n in range(1, 2 * d + 1):
        for clab, cc, (nu, nd) in states[n]:
            v, S2, Gam, tau = clab
            dG = sh.t["_irrep"][Gam]["dim"]
            tot = 0.0
            for plab, pc, (pu, pd) in states[n - 1]:
                v0, S02, Gam0, tau0 = plab
                if abs(S02 - S2) != 1:
                    continue
                Bs = cg.get((Gam0, gamma, Gam), [])
                if not Bs:
                    continue
                spin, sigma = spin_cg_top(S2, S02)
                dG0 = sh.t["_irrep"][Gam0]["dim"]
                # matrix elements <child k| a+_(i sigma) |parent k0>
                me = {}
                for k0 in range(dG0):
                    for i in range(d):
                        img = apply_op([(1.0, [("c", i, sigma)])], pc[k0])
                        for k in range(dG):
                            me[(k, k0, i)] = dot(cc[k], img)
                Rs = []
                for B in Bs:
                    s = sum(re_(B[k0 * d + i][k]) * me[(k, k0, i)]
                            for k in range(dG) for k0 in range(dG0) for i in range(d))
                    Rs.append(s / (dG * spin))
                # reconstruction (Wigner-Eckart)
                for (k, k0, i), val in me.items():
                    rec = spin * sum(re_(B[k0 * d + i][k]) * R for B, R in zip(Bs, Rs))
                    worst = max(worst, abs(rec - val))
                for r, R in enumerate(Rs):
                    tot += R * R
                    if abs(R) > 1e-12:
                        cfp.append({"n": n, "child": list(clab), "parent": list(plab), "r": r,
                                    "value": round(R, 13), "value_ssq": ssq(R)})
            assert abs(tot - n) < 1e-8, (group, gamma, n, clab, tot)
    assert worst < 1e-9, (group, gamma, worst)
    st = {str(n): [list(lab) for lab, _, _ in states[n]] for n in sorted(states)}
    t = {"format": L.FORMAT, "kind": "cfp", "name": f"{group} {gamma} shell",
         "description": f"cfp of the shell {gamma}^n (n = 0..{2 * d}) of {group}, spin-orbitals {gamma} x 1/2; "
                        f"states labelled [v, 2S, Gamma, tau]",
         "convention": __doc__.split("Usage:")[0].strip(),
         "generator": "tools/gen_shells.py",
         "lean": ["Seniority", "QuasiSpin", "QuasiSpinNorm", "ShellQS", "ShellSen", "ShellON", "HoweSenHole",
                  "Electrons", "GramMult", "Holes"],
         "shell": {"group": group, "table": f"{group}.json", "orbital": gamma, "dim": d, "spin": "1/2"},
         "labels": ["v", "2S", "Gamma", "tau"], "states": st, "cfp": cfp,
         "checks": {"reconstruction_max_error": worst}}
    if with_states:
        return t, sh, states
    return t


def main(args):
    todo = args or SHELLS
    for s in todo:
        g, x = s.split(":", 1)
        t = build(g, x)
        if s in HP_SHELLS:
            import hpshell
            hpshell.fill(t)
        fn = x.replace("'", "p").replace('"', "pp")
        path = os.path.join(ROOT, "tables", "lf", f"shell_{g}_{fn}.json")
        L.dump(t, path)
        nst = sum(len(v) for v in t["states"].values())
        print(f"{g} {x}: d = {t['shell']['dim']}, {nst} state labels, {len(t['cfp'])} cfp, "
              f"reconstruction error {t['checks']['reconstruction_max_error']:.1e} -> {os.path.relpath(path, ROOT)}")


if __name__ == "__main__":
    main(sys.argv[1:])
