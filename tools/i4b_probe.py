"""I4b probe: explicit maps from V_n (x) X (X = T2, G, E2' subspaces) onto the channels, by transvectants.
Checks: each map nonzero, same-channel maps independent (rank of the stacked maps), test vectors at (1,1),
and for subspace targets that the image leaves the complement (pG, pT2, image of bI7)."""
from fractions import Fraction as F
from itertools import product

# polynomials in (x, y): dict {(a, b): coeff}


def mono(n, k):
    return {(n - k, k): F(1)}


def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}


def lin(*terms):
    r = {}
    for c, p in terms:
        r = add(r, p, c)
    return r


def trv(r, f, v):
    """Delta Omega^r (f(x2,y2) v(x1,y1)), Omega = dx1 dy2 - dy1 dx2."""
    P = {}
    for (a, b), c in v.items():
        for (e, g), h in f.items():
            k = (a, b, e, g)
            P[k] = P.get(k, 0) + c * h
    for _ in range(r):
        Q = {}
        for (a, b, e, g), c in P.items():
            if a and g:
                k = (a - 1, b, e, g - 1)
                Q[k] = Q.get(k, 0) + c * a * g
            if b and e:
                k = (a, b - 1, e - 1, g)
                Q[k] = Q.get(k, 0) - c * b * e
        P = {k: v for k, v in Q.items() if v}
    out = {}
    for (a, b, e, g), c in P.items():
        out[(a + e, b + g)] = out.get((a + e, b + g), 0) + c
    return {k: v for k, v in out.items() if v}


f12 = {(11, 1): F(1), (6, 6): F(11), (1, 11): F(-1)}
eT2 = [mono(6, 3), lin((3, mono(6, 1)), (-1, mono(6, 6))), lin((1, mono(6, 0)), (3, mono(6, 5)))]
eG = [mono(6, 2), mono(6, 4), lin((2, mono(6, 1)), (1, mono(6, 6))), lin((1, mono(6, 0)), (-2, mono(6, 5)))]
eE2 = [lin((1, mono(7, 0)), (-7, mono(7, 5))), lin((7, mono(7, 2)), (1, mono(7, 7)))]
sub = {'T2': eT2, 'G': eG, 'E2': eE2}


def vec(p, n):
    return [p.get((n - k, k), F(0)) for k in range(n + 1)]


def rank(rows):
    M = [list(r) for r in rows]
    rk, col = 0, 0
    ncol = len(M[0]) if M else 0
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                t = M[i][col] / M[rk][col]
                M[i] = [a - t * b for a, b in zip(M[i], M[rk])]
        rk += 1
        col += 1
    return rk


bI7_img = [vec(trv(5, f12, mono(5, k)), 7) for k in range(6)]
compl = {6: {'T2': [vec(e, 6) for e in eG], 'G': [vec(e, 6) for e in eT2]}, 7: {'E2': bI7_img}}


def apply(steps, u, w):
    """steps: list of ('B', r) first (bilinear trv r w u), then ('F', r) transvectants with f12."""
    (_, r0), rest = steps[0], steps[1:]
    p = trv(r0, w, u)
    for _, r in rest:
        p = trv(r, f12, p)
    return p


def deg(steps, n, m):
    d = n + m - 2 * steps[0][1]
    for _, r in steps[1:]:
        d = d + 12 - 2 * r
    return d


# products: (n, X, [(channel, steps)])
prods = [
    (3, 'G', [("G'", [('B', 3)]), ("I'", [('B', 2)]), ("I'", [('B', 1), ('F', 7)])]),
    (5, 'T2', [("E1'", [('B', 5)]), ("G'", [('B', 4)]), ("I'", [('B', 3)]), ("I'", [('B', 2), ('F', 7)])]),
    (5, 'G', [("E1'", [('B', 5)]), ("G'", [('B', 4)]), ("G'", [('B', 1), ('F', 9)]), ("I'", [('B', 3)]),
              ("I'", [('B', 2), ('F', 7)]), ("E2'", [('B', 2)])]),
    (3, 'T2', [("G'", [('B', 3)]), ("I'", [('B', 2)]), ("E2'", [('B', 1)])]),
    (3, 'E2', [('H', [('B', 3)]), ('T2', [('B', 2)])]),
    (5, 'E2', [('T1', [('B', 5)]), ('H', [('B', 4)]), ('G', [('B', 3)])]),
]
for n, X, maps in prods:
    m = {'T2': 6, 'G': 6, 'E2': 7}[X]
    basis = list(product(range(n + 1), range(len(sub[X]))))
    print(f"== V{n} x {X} (dim {len(basis)})")
    mats = {}
    for ch, st in maps:
        N = deg(st, n, m)
        cols = [vec(apply(st, mono(n, k), sub[X][j]), N) for k, j in basis]
        flat = [c for col in cols for c in col]
        info = f"  {ch} via {st} -> V{N}: nonzero {any(flat)}"
        if N in compl and ch.rstrip("'") in compl[N]:
            C = compl[N][ch.rstrip("'")]
            hits = [(k, j) for (k, j), col in zip(basis, cols) if rank(C + [col]) > rank(C)]
            info += f", leaves complement at {hits[:3]}"
        else:
            vals = [(k, j, sum(col)) for (k, j), col in zip(basis, cols) if sum(col)]
            info += f", nonzero values at (1,1): {vals[:2]}"
        print(info)
        mats.setdefault(ch, []).append((st, flat, cols))
    for ch, L in mats.items():
        if len(L) > 1:
            print(f"  {ch}: rank of the {len(L)} maps = {rank([f for _, f, _ in L])}")
            # 2x2 determinant of (1,1)-values on two test vectors
            v1 = [sum(c) for c in L[0][2]]
            v2 = [sum(c) for c in L[1][2]]
            best = None
            for a in range(len(basis)):
                for b in range(a + 1, len(basis)):
                    dtm = v1[a] * v2[b] - v1[b] * v2[a]
                    if dtm:
                        best = (basis[a], basis[b], dtm)
                        break
                if best:
                    break
            print(f"    test vectors {best}")
