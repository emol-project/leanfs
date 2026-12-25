"""Integrals from representatives of the orbits of the group (docs/SHELL_ENGINE.md, section 17; request R25). Standard
library only; a reference for the formulas, not made for speed.

The functions of the program are grouped in BLOCKS (one atom, one contracted radial function, one l). An element s of
the group moves block P to block s(P) and acts inside it by a matrix: rho(s) has nonzero entries only in the rows of
s(P) and the columns of P. A quartet of blocks (P, Q, R, S) has the integrals I[PQRS] = (chi_p chi_q | chi_r chi_t) for
p in P, ...; the group and the 8 permutations of the labels (pq|rs) = (qp|rs) = (pq|sr) = (rs|pq) act on quartets.

  block_perm     the permutation of the blocks made by rho(s)
  orbits         representatives Q0 of the orbits of G x W (W the permutations of the labels), each with the weight
                 |orbit| / |W Q0| and the list W Q0
  skeleton       the integrals on the quartets W Q0 of the representatives, times the weight, made from I[Q0] alone
  symmetrize     (1/|G|) sum_s rho(s)^T J rho(s): the Coulomb and exchange matrices from the skeleton
  jk             J and K of a density from integrals (dictionary or 4-index list)
  count_orbits   the number of orbits of ordered quartets under G and under G x W (Burnside), from the permutations

The rule: X^kappa(ab; cd), h(a, d) and every other number that is a contraction of the integrals with a tensor made of
intertwiners are the same numbers made from the skeleton; J and K of an invariant density are symmetrize(J, K of the
skeleton). checks/check_orbit_reps.py tests this module.
"""
import itertools

# The permutations of the four labels that leave (pq|rs) unchanged: the new label i is the old label W[.][i].
W4 = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 0, 1), (2, 3, 1, 0), (3, 2, 1, 0)]
W2 = [(0, 1), (1, 0)]


def block_perm(R, blocks, tol=1e-12):
    """[s(P) for P]: the block that holds the image of block P under the matrix R (column q = the image of chi_q)."""
    where = {p: b for b, ps in enumerate(blocks) for p in ps}
    out = []
    for ps in blocks:
        hit = {where[r] for q in ps for r in range(len(R)) if abs(R[r][q]) > tol}
        if len(hit) != 1:
            raise ValueError(f"block {ps} goes to {sorted(hit)}: not a permutation of blocks")
        out.append(hit.pop())
    return out


def _act(perm, Q):
    return tuple(perm[x] for x in Q)


def _perm(w, Q):
    return tuple(Q[i] for i in w)


def orbits(perms, nblocks, k=4):
    """[(Q0, weight, [Q' in W Q0])] for the orbits of G x W on ordered k-tuples of blocks (k = 4 or 2); `perms` the
    permutations of all elements of G. weight = |orbit of G x W| / |W Q0|."""
    W = W4 if k == 4 else W2
    seen, out = set(), []
    for Q0 in itertools.product(range(nblocks), repeat=k):
        if Q0 in seen:
            continue
        wq = list(dict.fromkeys(_perm(w, Q0) for w in W))
        orb = {_act(p, Q) for p in perms for Q in wq}
        seen |= orb
        out.append((Q0, len(orb) // len(wq), wq))
        if len(orb) % len(wq):
            raise ArithmeticError("the orbit is not a union of whole W-orbits")
    return out


def skeleton(I0, blocks, reps):
    """The skeleton: a dictionary (p, q, r, t) -> weight * integral, for the quartets W Q0 of all representatives.
    I0(Q0) gives the integrals of the representative block quartet Q0 only, as a dictionary over the local indices
    (i, j, k, l) (i the position inside block Q0[0], ...). The other quartets of W Q0 are filled by permuting labels."""
    k = len(reps[0][0])
    W = W4 if k == 4 else W2
    out = {}
    for Q0, wt, wq in reps:
        vals = I0(Q0)
        for w in W:
            Q = _perm(w, Q0)
            for loc, v in vals.items():
                loc2 = _perm(w, loc)
                out[tuple(blocks[Q[i]][loc2[i]] for i in range(k))] = wt * v
    return out


def symmetrize(J, rhos):
    """(1/|G|) sum_s rho(s)^T J rho(s), for J the matrix of a bilinear form over the functions (J_pq = <chi_p|J|chi_q>)."""
    n = len(J)
    out = [[0.0] * n for _ in range(n)]
    for R in rhos:
        JR = [[sum(J[p][r] * R[r][q] for r in range(n) if R[r][q]) for q in range(n)] for p in range(n)]
        for p, q in itertools.product(range(n), repeat=2):
            out[p][q] += sum(R[r][p] * JR[r][q] for r in range(n) if R[r][p])
    return [[x / len(rhos) for x in row] for row in out]


def jk(g, D, n):
    """J_pq = sum (pq|rt) D_rt, K_pq = sum (pr|qt) D_rt; g a dictionary over (p, q, r, t) (missing entries zero)."""
    J = [[0.0] * n for _ in range(n)]
    K = [[0.0] * n for _ in range(n)]
    for (p, q, r, t), v in g.items():
        J[p][q] += v * D[r][t]
        K[p][r] += v * D[q][t]
    return J, K


def count_orbits(perms):
    """(orbits of ordered quartets under G, under G x W), by Burnside's lemma from the permutations of the blocks."""
    n = len(perms[0])

    def power(p, m):
        out = list(range(n))
        for _ in range(m):
            out = [p[x] for x in out]
        return out

    def fix(p):
        return sum(1 for i, x in enumerate(p) if i == x)
    g = sum(fix(p) ** 4 for p in perms)
    gw = 0
    for p in perms:
        for w in W4:
            seen, prod = set(), 1
            for i in range(4):
                if i in seen:
                    continue
                L, j = 0, i
                while j not in seen:
                    seen.add(j)
                    j = w[j]
                    L += 1
                prod *= fix(power(p, L))
            gw += prod
    if g % len(perms) or gw % (8 * len(perms)):
        raise ArithmeticError("Burnside's count is not an integer")
    return g // len(perms), gw // (8 * len(perms))
