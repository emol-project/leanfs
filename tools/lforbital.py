"""The orbitals of an integral program in the basis of the tables, for linear molecules (docs/SHELL_ENGINE.md,
section 15). Standard library only; a reference for the rule, not made for speed.

The tables need, for every shell with Lambda > 0, the two real orbitals
    c = f(rho, z) cos(Lambda phi),   s = f(rho, z) sin(Lambda phi),   the SAME f, the same zero of phi for all shells.
A program that works in C2v or D2h gives orbitals that are even or odd under the reflections, but it does not give the
relative sign of c and s, it may order them in any way, and for an open shell its two components may have different f.

The rule. Two one-electron operators in the basis of the orbitals are enough:
  * the reflection sigma in ONE plane that contains the axis (the same plane for all shells): c is even, s is odd;
  * D = x d/dy - y d/dx = d/dphi (real, antisymmetric; i L_z in units of hbar), D[p][q] = <p| D |q>:
        D c = -Lambda s,   D s = Lambda c.
So: the even orbital is c, Lambda is the length of D c, and s = -D c / Lambda. The odd orbitals of the program are
not used, except for the test that the s made in this way lie in their span. What remains free is one sign for the
shell as a whole. Apply the rule to all orbitals, and choose an active space afterwards, as complete shells.

A caution. If the partner of c is missing altogether (an active space with one component of a pi pair), D has no
matrix element to c inside the space and c looks like a sigma orbital. This cannot be seen from D between the given
orbitals; give also lam2[p] = <p| -D^2 |p> = Lambda^2, computed in the full basis of the program (the squared length of
D p there).

If the orbitals themselves are not even or odd (a degenerate pair rotated into itself, as from a program without
symmetry), give the matrix of the reflection, R[p][q] = <p| sigma |q>, instead of the signs. Orbitals of different
Lambda may be mixed too (sigma with delta, pi with phi, in the field of an open shell). In both cases the c are taken
from the even part with a definite Lambda of the |p>; nothing is lost as long as the space of the orbitals is closed.
`leaks` says how far it is from that.

`reduced` applied to integrals without the symmetry gives their average over the group (section 15).

`linear_shells` gives the shells and the matrix from the orbitals to the table basis, `transform` the integrals in the
new basis, `reduced` the integrals h(a, d), X^kappa(ab; cd) (with the representatives of section 13) and the residual:
the largest violation of the symmetry, which must be zero to the accuracy of the integrals.
checks/check_orbital_frame.py and checks/check_orbital_molecule.py test this module.
"""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lfshell as S  # noqa: E402
import lflinear as LL  # noqa: E402


class NotClosed(ValueError):
    """The orbitals do not form complete shells (or have no definite Lambda, reflection or parity)."""


def even_orbitals(D, R, tol=1e-6):
    """[(p, Lambda, coefficients)]: an orthonormal basis of the orbitals that are even under the reflection and have a
    definite Lambda, in the order of the orbitals p that have the largest part in it. An orbital of the program that is
    of this kind is kept as it is."""
    n = len(R)
    M = [[sum(D[k][p] * D[k][q] for k in range(n)) for q in range(n)] for p in range(n)]                     # -D^2
    top = int(math.sqrt(max(sum(abs(v) for v in row) for row in M)) + 0.5) if n else 0
    out = []
    for lam in range(top + 1):
        # the projector on the eigenvalue lam^2 of M, as a polynomial in M
        Q = [[0.5 * (R[p][q] + (p == q)) for q in range(n)] for p in range(n)]
        for x in range(top + 1):
            if x != lam:
                Q = [[sum(M[p][k] * Q[k][q] for k in range(n)) - x * x * Q[p][q] for q in range(n)] for p in range(n)]
                Q = [[v / (lam * lam - x * x) for v in row] for row in Q]
        rank = sum(Q[p][p] for p in range(n))
        if abs(rank - round(rank)) > n * tol:
            raise NotClosed(f"Lambda = {lam}: a part of a shell ({rank:.6f}) in the space of the orbitals")
        rest = {p: [Q[q][p] for q in range(n)] for p in range(n)}
        for _ in range(round(rank)):
            p = max(rest, key=lambda k: sum(v * v for v in rest[k]))
            nrm = math.sqrt(sum(v * v for v in rest[p]))
            if nrm < tol:
                raise NotClosed(f"Lambda = {lam}: fewer orbitals than the trace of the projector")
            e = [v / nrm if abs(v) > 1e-14 else 0.0 for v in rest.pop(p)]
            out.append((p, lam, e))
            for k in rest:
                y = sum(a * b for a, b in zip(e, rest[k]))
                rest[k] = [b - y * a for a, b in zip(e, rest[k])]
    return sorted(out)


def leaks(D, R, lam2):
    """For each orbital p the length of the part of D|p> and of sigma|p> outside the space of the orbitals:
    sqrt(<p| -D^2 |p> - sum_q D[q][p]^2), sqrt(1 - sum_q R[q][p]^2). All zero if and only if the space is closed under
    the group, that is, made of complete shells."""
    n = range(len(D))
    return [(math.sqrt(max(0.0, lam2[p] - sum(D[q][p] ** 2 for q in n))),
             math.sqrt(max(0.0, 1.0 - sum(R[q][p] ** 2 for q in n)))) for p in n]


def linear_shells(D, refl, parity=None, lam2=None, tol=1e-6):
    """D: the matrix of d/dphi between the orthonormal orbitals (one overall sign, the same for all, does not
    matter); refl[p] = +1 or -1 under the reflection, or the matrix <p| sigma |q>; parity[p] = 'g' or 'u', or None for
    C_inf_v; lam2[p] = <p| -D^2 |p> from the full basis (recommended, see above), or None.
    Returns [(label, [columns])]: the shells in the order of their even orbitals, each column the coefficients of one
    component (Sigma: one, else c, s) in the orbitals of the program."""
    n = len(D)
    lin = LL.Linear(inversion=parity is not None)
    if any(abs(D[p][q] + D[q][p]) > tol for p in range(n) for q in range(n)):
        raise NotClosed("D is not antisymmetric")
    for p in range(n if lam2 is not None else 0):
        ll = sum(D[q][p] ** 2 for q in range(n))
        if abs(lam2[p] - ll) > tol * max(1, lam2[p]):
            raise NotClosed(f"orbital {p}: <-D^2> = {lam2[p]:.6f}, but {ll:.6f} inside the space of the orbitals: a "
                            f"partner is missing")
    shells = []
    R = refl if n and isinstance(refl[0], (list, tuple)) else [[float(refl[p]) * (p == q) for q in range(n)]
                                                                for p in range(n)]
    if any(abs(sum(R[p][k] * R[k][q] for k in range(n)) - (p == q)) > tol for p in range(n) for q in range(n)):
        raise NotClosed("the square of the reflection is not 1: the space of the orbitals is not closed")
    for p, lam, unit in even_orbitals(D, R, tol):
        col = [sum(D[q][r] * unit[r] for r in range(n)) for q in range(n)]
        ll = sum(v * v for v in col)
        # D D c = -Lambda^2 c : a definite Lambda, and the partner is in the space
        dd = [sum(D[q][r] * col[r] for r in range(n)) for q in range(n)]
        if any(abs(dd[q] + lam * lam * unit[q]) > tol * max(1, lam * lam) for q in range(n)):
            raise NotClosed(f"orbital {p}: Lambda^2 = {ll:.6f}, the partner is not in the space of the orbitals")
        par = parity[p] if parity is not None else None
        if lam == 0:
            shells.append((lin.name("+", 0, par), [unit]))
            continue
        s = [-v / lam for v in col]
        rs = [sum(R[q][r] * s[r] for r in range(n)) for q in range(n)]
        for q in range(n):
            if abs(rs[q] + s[q]) > tol or (abs(s[q]) > tol and parity is not None and parity[q] != par):
                raise NotClosed(f"orbital {p}: the partner has the wrong symmetry")
        shells.append((lin.name("E", lam, par), [unit, s]))
    if sum(len(c) for _, c in shells) != n:
        raise NotClosed(f"{n} orbitals, {sum(len(c) for _, c in shells)} in complete shells")
    return shells


def transform(h, g, shells):
    """(h, g, offsets) in the basis of the components of the shells, in the order of `shells`. g[p][q][r][s] = (pq|rs)
    in the orbitals of the program."""
    T = [c for _, cols in shells for c in cols]
    n, m = len(h), len(T)
    off, o = [], 0
    for _, cols in shells:
        off.append(o)
        o += len(cols)
    h2 = [[sum(T[a][p] * h[p][q] * T[b][q] for p in range(n) if T[a][p] for q in range(n) if T[b][q])
           for b in range(m)] for a in range(m)]
    cur = {(p, q, r, s): g[p][q][r][s] for p, q, r, s in itertools.product(range(n), repeat=4)}
    sizes = [n, n, n, n]
    for ax in range(4):
        sizes[ax] = m
        cur = {k: sum(T[k[ax]][p] * cur[k[:ax] + (p,) + k[ax + 1:]] for p in range(n) if T[k[ax]][p])
               for k in itertools.product(*[range(x) for x in sizes])}
    return h2, cur, off


def reduced(h, g, labels, off, tab):
    """h(a, d) and X^kappa(ab; cd) (all ordered labels) from the integrals over the components, and the residual
    max |integral - its value from h(a, d), X|. If the integrals have not the symmetry of the group, the values made
    from h(a, d), X are their average over the group. `tab`: lflinear.Linear(..) or lfshell.Grp(..)."""
    N = len(labels)
    d = [tab.dim(x) for x in labels]
    res = 0.0
    hred, X = {}, {}
    for a, b in itertools.product(range(N), repeat=2):
        v = sum(h[off[a] + i][off[b] + i] for i in range(d[a])) / d[a] if labels[a] == labels[b] else 0.0
        if labels[a] == labels[b]:
            hred[(a, b)] = v
        for i, j in itertools.product(range(d[a]), range(d[b])):
            want = v if labels[a] == labels[b] and i == j else 0.0
            res = max(res, abs(h[off[a] + i][off[b] + j] - want))
    for a, b, c, e in itertools.product(range(N), repeat=4):
        ks = [k for k in tab.products(labels[a], labels[b]) if k in tab.products(labels[c], labels[e])]
        idx = list(itertools.product(range(d[a]), range(d[b]), range(d[c]), range(d[e])))
        val = {t: g[(off[a] + t[0], off[b] + t[1], off[c] + t[2], off[e] + t[3])] for t in idx}
        rec = {t: 0.0 for t in idx}
        for k in ks:
            B1, B2 = tab.cgs(labels[a], labels[b], k)[0], tab.cgs(labels[c], labels[e], k)[0]
            w = {t: sum(x * y for x, y in zip(B1[t[0] * d[b] + t[1]], B2[t[2] * d[e] + t[3]])) for t in idx}
            x = sum(w[t] * val[t] for t in idx) / tab.dim(k)
            X[(a, b, c, e, k)] = x
            for t in idx:
                rec[t] += x * w[t]
        res = max(res, max(abs(val[t] - rec[t]) for t in idx))
    return hred, X, res


def rebuild(hred, X, labels, off, tab):
    """The integrals over the components from h(a, d), X^kappa(ab; cd). After `reduced`: the average of the integrals
    over the group."""
    d = [tab.dim(x) for x in labels]
    m = sum(d)
    h = [[0.0] * m for _ in range(m)]
    for (a, b), v in hred.items():
        for i in range(d[a]):
            h[off[a] + i][off[b] + i] = v
    g = {k: 0.0 for k in itertools.product(range(m), repeat=4)}
    for (a, b, c, e, k), v in X.items():
        B1, B2 = tab.cgs(labels[a], labels[b], k)[0], tab.cgs(labels[c], labels[e], k)[0]
        for i, j, p, q in itertools.product(range(d[a]), range(d[b]), range(d[c]), range(d[e])):
            g[(off[a] + i, off[b] + j, off[c] + p, off[e] + q)] += v * sum(
                x * y for x, y in zip(B1[i * d[b] + j], B2[p * d[e] + q]))
    return h, g
