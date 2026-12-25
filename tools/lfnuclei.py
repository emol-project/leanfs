"""Operators of a set of equivalent nuclei as tensors of the group (hexpr R34; docs/SHELL_ENGINE.md section 21).

The group moves the nuclei {A_1, ..., A_n} (one orbit, A_1 the representative). The operators o^(A_i)_h of one kind
(h the components of its rank: "fc" one, "pso" the axial vector (x, y, z), "sd" the symmetric traceless tensors of rank
2 in the basis E_h of lfrank.CART2) move as

    R(g) o^(A_i)_h R(g)^-1 = sum_h' D(g)_(h' h) o^(A_(pi_g i))_h',     g A_i = A_(pi_g i),

that is as M(g) = (permutation of the nuclei) (x) D(g) on the index (i, h) (i first). `orbit_tensors` splits it into
the irreps of the table: o^(kappa, r, q) = sum_(i h) c^(kappa r q)_(i h) o^(A_i)_h moves with rho_kappa(g) of the table
(copy r, component q). Copies: as the couplings of the tables (tools/gen_groups.py): the candidates e_(i, h) in
lexicographic order, w = P^kappa_00 e for the first candidate whose projection is independent of the earlier copies
(orthogonalized, normalized), the components P^kappa_q0 w, P^kappa_kl = (d/|G|) sum_g rho_kappa(g)_kl M(g) (real irreps).
The c are orthonormal and complete. Standard library only.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lfrank as RK  # noqa: E402

KINDS = ("fc", "pso", "sd")


def re_(v):
    return complex(v).real


def ops(t):
    return t["group"]["operations"]


def det3(R):
    return (R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1]) - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0]))


def apply3(R, v):
    return [sum(R[a][b] * v[b] for b in range(3)) for a in range(3)]


def orbit(t, A1, tol=1e-8):
    """(positions, perm): perm[g][i] = j with g A_i = A_j."""
    pos = [list(map(float, A1))]
    for R in ops(t):
        v = apply3(R, pos[0])
        if all(max(abs(v[a] - p[a]) for a in range(3)) > tol for p in pos):
            pos.append(v)
    perm = []
    for R in ops(t):
        row = []
        for p in pos:
            v = apply3(R, p)
            js = [j for j, q in enumerate(pos) if max(abs(v[a] - q[a]) for a in range(3)) < tol]
            assert len(js) == 1
            row.append(js[0])
        perm.append(row)
    return pos, perm


def kind_rep(t, kind):
    """D(g) for the components of the kind."""
    out = []
    for R in ops(t):
        if kind == "fc":
            out.append([[1.0]])
        elif kind == "pso":
            d = det3(R)
            out.append([[d * R[a][b] for b in range(3)] for a in range(3)])
        else:
            E = RK.CART2
            D = []
            for hp in range(5):
                row = []
                for h in range(5):
                    RE = [[sum(R[a][i] * E[h][i][j] * R[b][j] for i in range(3) for j in range(3)) for b in range(3)]
                          for a in range(3)]
                    row.append(sum(E[hp][a][b] * RE[a][b] for a in range(3) for b in range(3)))
                D.append(row)
            out.append(D)
    return out


def big_rep(perm, D):
    """M(g) on the index i * nh + h."""
    n, nh = len(perm[0]), len(D[0])
    out = []
    for g, Dg in enumerate(D):
        M = [[0.0] * (n * nh) for _ in range(n * nh)]
        for i in range(n):
            j = perm[g][i]
            for h in range(nh):
                for hp in range(nh):
                    M[j * nh + hp][i * nh + h] = Dg[hp][h]
        out.append(M)
    return out


def matvec(M, v):
    return [sum(M[a][b] * v[b] for b in range(len(v))) for a in range(len(M))]


def orbit_tensors(t, A1, kind, perm_override=None):
    """[(kappa, copy, [c^q])] over the irreps of the table in their order; c^q a list over (i, h)."""
    pos, perm = orbit(t, A1)
    if perm_override is not None:
        perm = perm_override
    D = kind_rep(t, kind)
    Ms = big_rep(perm, D)
    N = len(Ms[0])
    nG = len(Ms)
    out = []
    for r in t["irreps"]:
        kap, d = r["label"], r["dim"]
        rho = [[[re_(x) for x in row] for row in Mk] for Mk in r["matrices"]]
        chi_k = [sum(rho[g][q][q] for q in range(d)) for g in range(nG)]
        chi_M = [sum(Ms[g][a][a] for a in range(N)) for g in range(nG)]
        mult = round(sum(a * b for a, b in zip(chi_k, chi_M)) / nG)

        def P(k, l, v):
            acc = [0.0] * N
            for g in range(nG):
                c = rho[g][k][l]
                if abs(c) < 1e-15:
                    continue
                w = matvec(Ms[g], v)
                for a in range(N):
                    acc[a] += c * w[a]
            return [d * x / nG for x in acc]

        firsts = []
        for e in range(N):
            if len(firsts) == mult:
                break
            cand = [1.0 if a == e else 0.0 for a in range(N)]
            w = P(0, 0, cand)
            for f in firsts:
                s = sum(x * y for x, y in zip(w, f))
                w = [x - s * y for x, y in zip(w, f)]
            nrm = math.sqrt(sum(x * x for x in w))
            if nrm < 1e-7:
                continue
            w = [x / nrm for x in w]
            firsts.append(w)
            out.append((kap, len(firsts) - 1, [P(q, 0, w) for q in range(d)]))
        assert len(firsts) == mult, (kap, mult, len(firsts))
    return out


def stabilizer(perm):
    return [g for g, row in enumerate(perm) if row[0] == 0]


def representative_rows(cs, nh):
    """The components of the representative nucleus: {(kappa, copy, q): [c^(kappa copy q)_(1, h)]}."""
    return {(k, r, q): c[q][:nh] for k, r, c in cs for q in range(len(c))}
