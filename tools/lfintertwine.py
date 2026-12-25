"""Shells of orbitals as intertwiners (docs/SHELL_ENGINE.md, section 16; LeanFS/OrbShell.lean). Standard library only; a
reference for the formulas, not made for speed.

A shell of the irrep gamma is a matrix F, one row for each function chi_p of the program, one column for each vector of
the basis of the table: the orbitals F e_i = sum_p F[p][i] chi_p. The condition is
    rho(s) F = F tau(s)    for a set of GENERATORS s of the group,
rho(s) the matrix of s on the functions (column q = the image of chi_q), tau(s) the matrix of the table. For a
continuous group a generator may be the derivative of a one-parameter group (d/dphi of a linear molecule).

  intertwiners   the solutions of the condition, orthonormal: one F for every copy of the irrep (symmetry orbitals)
  reduce_one     h(a, d) of an invariant operator between two shells
  combine        new shells as combinations of shells: F'_a = sum_mu C[mu][a] F_mu
  change_one, change_two    h(a, d), X^kappa(ab; cd) of the new shells from those of the old ones (no components)
  shell_part     the nearest combination of shells to a given set of orbitals, and the distance
  nearest_shells the nearest orthonormal shells to several sets of orbitals
  fock           dE/dC in the multiplicity space for an energy given by the coefficients of h(a, d), X^kappa(ab; cd)
checks/check_intertwiner.py tests this module.
"""
import itertools
import math


def mm(A, B):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in cols] for r in A]


def transpose(A):
    return [list(c) for c in zip(*A)]


def null_space(M, n, tol=1e-9):
    """A basis of the vectors x of length n with M x = 0 (elimination with full pivots)."""
    M = [list(r) for r in M]
    piv, row = [], 0
    free = list(range(n))
    while row < len(M) and free:
        v, i, j = max((abs(M[i][j]), i, j) for i in range(row, len(M)) for j in free)
        if v < tol:
            break
        M[row], M[i] = M[i], M[row]
        x = M[row][j]
        M[row] = [a / x for a in M[row]]
        for k in range(len(M)):
            if k != row and M[k][j]:
                y = M[k][j]
                M[k] = [a - y * b if b else a for a, b in zip(M[k], M[row])]
        piv.append(j)
        free.remove(j)
        row += 1
    out = []
    for j in sorted(free):
        x = [0.0] * n
        x[j] = 1.0
        for r, p in enumerate(piv):
            x[p] = -M[r][j]
        out.append(x)
    return out


def overlap(F, G, S):
    """(1/dim) tr F^T S G : the scalar product of the multiplicity space."""
    return sum(x * y for f, g in zip(F, mm(S, G)) for x, y in zip(f, g)) / len(F[0])


reduce_one = overlap          # the same formula with the matrix of any invariant operator in place of S


def intertwiners(rho, tau, S):
    """All F with rho(s) F = F tau(s) for the listed generators, orthonormal for `overlap`. rho, tau: lists of matrices
    in the same order; S: the overlap of the functions."""
    n, d = len(S), len(tau[0])
    eq = []
    for R, t in zip(rho, tau):
        for p, i in itertools.product(range(n), range(d)):
            row = [0.0] * (n * d)
            for q in range(n):
                row[q * d + i] += R[p][q]
            for j in range(d):
                row[p * d + j] -= t[j][i]
            if any(abs(v) > 1e-14 for v in row):
                eq.append(row)
    out = []
    for x in null_space(eq, n * d):
        F = [x[p * d:(p + 1) * d] for p in range(n)]
        for _ in range(2):
            for G in out:
                c = overlap(G, F, S)
                F = [[a - c * b for a, b in zip(f, g)] for f, g in zip(F, G)]
        nrm = math.sqrt(overlap(F, F, S))
        out.append([[a / nrm for a in f] for f in F])
    return out


def combine(Fs, C):
    """[sum_mu C[mu][a] F_mu for a]."""
    n, d = len(Fs[0]), len(Fs[0][0])
    return [[[sum(C[m][a] * Fs[m][p][i] for m in range(len(Fs))) for i in range(d)] for p in range(n)]
            for a in range(len(C[0]))]


def change_one(h, C):
    """h'(a, d) = sum C[mu][a] C[nu][d] h(mu, nu); h, C as dictionaries with missing entries zero, C[(mu, a)]."""
    out = {}
    for (m, n), v in h.items():
        for (m1, a), x in C.items():
            if m1 == m:
                for (n1, d), y in C.items():
                    if n1 == n:
                        out[(a, d)] = out.get((a, d), 0.0) + x * y * v
    return out


def change_two(X, C):
    """X'^kappa(ab; cd) = sum C[mu][a] C[nu][b] C[rho][c] C[sigma][d] X^kappa(mu nu; rho sigma), for all ordered labels.
    Only shells of the same irrep may be combined."""
    by = {}
    for (m, a), x in C.items():
        by.setdefault(m, []).append((a, x))
    cur = X
    for ax in range(4):
        new = {}
        for k, v in cur.items():
            for a, x in by.get(k[ax], []):
                k2 = k[:ax] + (a,) + k[ax + 1:]
                new[k2] = new.get(k2, 0.0) + x * v
        cur = new
    return cur


def shell_part(Fs, f0, S):
    """(C, distance): the combination sum C[mu] F_mu nearest to the orbitals f0 (same form as a shell, but without the
    condition); distance^2 = the mean over the components of |f0 e_i - sum C[mu] F_mu e_i|^2. Zero iff f0 is an
    intertwiner (if the F_mu are all of them)."""
    C = [overlap(F, f0, S) for F in Fs]
    return C, math.sqrt(max(0.0, overlap(f0, f0, S) - sum(x * x for x in C)))


def nearest_shells(Fs, f0s, S, sweeps=60):
    """(C, distances): the orthonormal combinations C[mu][a] of the shells F_mu nearest to the sets f0s[a], all of one
    irrep: the polar factor C0 (C0^T C0)^(-1/2) of the matrix C0 of `shell_part`, by the iteration
    C <- C (3 - C^T C)/2, for sets that are not far from shells (singular values of C0 below sqrt 3)."""
    parts = [shell_part(Fs, f, S) for f in f0s]
    C = transpose([c for c, _ in parts])
    n = len(f0s)
    for _ in range(sweeps):
        M = mm(transpose(C), C)
        if max(abs(M[i][j] - (i == j)) for i in range(n) for j in range(n)) < 1e-15:
            break
        C = mm(C, [[1.5 * (i == j) - 0.5 * M[i][j] for j in range(n)] for i in range(n)])
    return C, [x for _, x in parts]


def energy(gh, gX, h, X):
    """E = sum gh[(a, d)] h(a, d) + sum gX[(a, b, c, d, kappa)] X^kappa(ab; cd)."""
    return sum(v * h.get(k, 0.0) for k, v in gh.items()) + sum(v * X.get(k, 0.0) for k, v in gX.items())


def fock(gh, gX, h, X, shells):
    """F[(m, a)] = sum_mu C[mu][m] dE/dC[mu][a]: in every term of the energy the label a is replaced by m, one place at
    a time (m and a of the same irrep; h, X over all the shells, also those that are not in the energy)."""
    out = {}
    for m, a in itertools.product(shells, repeat=2):
        if shells[m] != shells[a]:
            continue
        v = 0.0
        for k, x in gh.items():
            for ax in range(2):
                if k[ax] == a:
                    v += x * h.get(k[:ax] + (m,) + k[ax + 1:], 0.0)
        for k, x in gX.items():
            for ax in range(4):
                if k[ax] == a:
                    v += x * X.get(k[:ax] + (m,) + k[ax + 1:], 0.0)
        out[(m, a)] = v
    return out
