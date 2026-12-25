"""The overlap of two coupling trees of at most four angular momenta in closed form (docs/SHELL_ENGINE.md, section 24,
item 6; hexpr R40, item 3). Standard library only.

Labels are doubled angular momenta (2L or 2S). A tree is a leaf (an int: the position of a factor) or a node
(left, right, label); `leaf` is the list of the labels of the leaves by position. The overlap <t1|t2> is that of
section 6 (lfshell.tree_overlap: the coupled tensors contracted over the components of the leaves and divided by the
dimension of the root). For O(3) the real couplings B^t of section 24, item 1 differ from the Clebsch-Gordan
couplings by one unitary matrix per irrep, so the same numbers hold in space (L) and in spin (S).

Three elements ([x] = 2x + 1, x undoubled in the formulas):
  * exchange:  (y x)^z = s(x, y, z) (x y)^z,  s = (-1)^(x + y - z);
  * 6j:        F(a, b, c; d)[e, f] = <((a b)^e c)^d | (a (b c)^f)^d> = (-1)^(a + b + c + d) sqrt([e][f]) {a b e; c d f};
  * 9j:        <((a b)^e (c d)^f)^g | ((a c)^h (b d)^k)^g> = sqrt([e][f][h][k]) {a b e; c d f; h k g}.
The trees of the chains of section 6 against the source tree ((0 3)^k1 (1 2)^k2)^k fall into four kinds by their shape
(the 75 cases of chain_patterns.json: 6, 13, 16, 40):
  * the same two pairs {0 3}, {1 2}:                       delta delta (and exchange signs);
  * two other pairs:                                       one 9j;
  * (((p q)^e r)^f d)^k with {p q} a pair of the source:   delta(e, h) F(e, r, d; k)[f, k'];
  * the same shape, {p q} not a pair of the source:        F(q, p, r; f)[e, h] s(q, h, f) F(h, q, d; k)[f, k'],
    h the label of the source pair {p r}, k' that of the other source pair.
An exchange sign s is put on every node whose children stand in the other order than the formula needs (`signed`).
No sum over inner labels occurs; the 9j is one sum of three 6j. Two trees of three leaves need one 6j; two different
chains of four leaves are a double sum through the trees of two pairs (not needed for section 6).
"""
import functools
import math
from fractions import Fraction as Fr


@functools.lru_cache(None)
def tri(a, b, c):
    return abs(a - b) <= c <= a + b and (a + b + c) % 2 == 0


_fac = functools.lru_cache(None)(math.factorial)
CONTROL_NO_S = False                                     # a control for checks/check_tree_closed.py only


def _delta2(x, y, z):
    return Fr(_fac((x + y - z) // 2) * _fac((x - y + z) // 2) * _fac((y + z - x) // 2), _fac((x + y + z) // 2 + 1))


@functools.lru_cache(None)
def six(a, b, c, d, e, f):
    """{a b c; d e f}, doubled arguments (Racah's formula, the sum exact)"""
    if not (tri(a, b, c) and tri(a, e, f) and tri(d, b, f) and tri(d, e, c)):
        return 0.0
    T = [(a + b + c) // 2, (a + e + f) // 2, (d + b + f) // 2, (d + e + c) // 2]
    Q = [(a + b + d + e) // 2, (b + c + e + f) // 2, (c + a + f + d) // 2]
    s = sum(Fr((-1) ** t * _fac(t + 1), math.prod([_fac(t - x) for x in T] + [_fac(q - t) for q in Q]))
            for t in range(max(T), min(Q) + 1))
    D = _delta2(a, b, c) * _delta2(a, e, f) * _delta2(d, b, f) * _delta2(d, e, c)
    return float(s) * math.sqrt(D)


def nine(a, b, c, d, e, f, g, h, i):
    """{a b c; d e f; g h i}, doubled arguments: sum_x (-1)^(2x) [x] {a b c; f i x} {d e f; b x h} {g h i; x a d}"""
    lo, hi = max(abs(a - i), abs(b - f), abs(d - h)), min(a + i, b + f, d + h)
    return sum((-1) ** x * (x + 1) * six(a, b, c, f, i, x) * six(d, e, f, b, x, h) * six(g, h, i, x, a, d)
               for x in range(lo, hi + 1, 2))


def F(a, b, c, d, e, f):
    """<((a b)^e c)^d | (a (b c)^f)^d>"""
    return (-1) ** ((a + b + c + d) // 2) * math.sqrt((e + 1) * (f + 1)) * six(a, b, e, c, d, f)


def s(x, y, z):
    return (-1) ** ((x + y - z) // 2)


def lab(t, leaf):
    return leaf[t] if isinstance(t, int) else t[2]


def leaves(t):
    return frozenset([t]) if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def signed(t, want, leaf):
    """the node t with its child of the leaves `want` on the left: (sign, left, right)"""
    l, r, z = t
    return (1, l, r) if leaves(l) == want else (s(lab(l, leaf), lab(r, leaf), z), r, l)


def valid(t, leaf):
    return isinstance(t, int) or (valid(t[0], leaf) and valid(t[1], leaf) and tri(lab(t[0], leaf), lab(t[1], leaf), t[2]))


def overlap(t1, t2, leaf):
    """<t1|t2> of two trees over the same leaves"""
    if lab(t1, leaf) != lab(t2, leaf) or not valid(t1, leaf) or not valid(t2, leaf):
        return 0.0
    return _ov(t1, t2, leaf)


def _ov(t1, t2, leaf):
    if isinstance(t1, int):
        return 1.0
    if lab(t1, leaf) != lab(t2, leaf):
        return 0.0
    S1, S2 = {leaves(t1[0]), leaves(t1[1])}, {leaves(t2[0]), leaves(t2[1])}
    z = t1[2]
    if S1 == S2:                                         # the same split: the product of the parts
        g, l, r = signed(t2, leaves(t1[0]), leaf)
        if lab(l, leaf) != lab(t1[0], leaf) or lab(r, leaf) != lab(t1[1], leaf):
            return 0.0
        return g * _ov(t1[0], l, leaf) * _ov(t1[1], r, leaf)
    b1, b2 = max(map(len, S1)), max(map(len, S2))
    if len(leaves(t1)) == 3:                             # ((p q)^e r) against ((q r)^f p): one 6j
        P1 = next(x for x in S1 if len(x) == 2)
        P2 = next(x for x in S2 if len(x) == 2)
        q, = P1 & P2
        p, = P1 - P2
        r, = P2 - P1
        g1, A, _ = signed(t1, P1, leaf)
        g2, _, _ = signed(A, frozenset([p]), leaf)
        g3, _, C = signed(t2, frozenset([p]), leaf)
        g4, _, _ = signed(C, frozenset([q]), leaf)
        return g1 * g2 * g3 * g4 * F(leaf[p], leaf[q], leaf[r], z, A[2], C[2])
    if b1 == b2 == 2:                                    # two different pairings: one 9j
        l1, r1 = t1[0], t1[1]
        p, q = l1[0], l1[1]
        a, b = r1[0], r1[1]
        g = 1
        if frozenset([p, a]) not in S2:
            g *= s(leaf[a], leaf[b], r1[2])
            a, b = b, a
        g2, H, K = signed(t2, frozenset([p, a]), leaf)
        g3, _, _ = signed(H, frozenset([p]), leaf)
        g4, _, _ = signed(K, frozenset([q]), leaf)
        e, f, h, k = l1[2], r1[2], H[2], K[2]
        return (g * g2 * g3 * g4 * math.sqrt((e + 1) * (f + 1) * (h + 1) * (k + 1))
                * nine(leaf[p], leaf[q], e, leaf[a], leaf[b], f, h, k, z))
    if b1 == 2 and b2 == 3:
        return _ov(t2, t1, leaf)
    if b1 == 3 and b2 == 2:                              # a chain of three and one leaf against two pairs
        T3 = next(x for x in S1 if len(x) == 3)
        g1, A, _ = signed(t1, T3, leaf)
        d, = leaves(t1) - T3
        f = A[2]
        P = next(leaves(c) for c in A[:2] if len(leaves(c)) == 2)
        r, = T3 - P
        g2, E, _ = signed(A, P, leaf)
        e = E[2]
        if P in S2:                                      # ((E r)^f d) against (E (r d)^k'): one 6j
            g3, E2, K = signed(t2, P, leaf)
            if E2[2] != e:
                return 0.0
            g4, _, _ = signed(K, frozenset([r]), leaf)
            return g1 * g2 * g3 * g4 * _ov(E, E2, leaf) * F(e, leaf[r], leaf[d], z, f, K[2])
        pr = next(x for x in S2 if r in x)               # the source pairs {p r}, {q d}: two 6j
        p, = pr - {r}
        q, = P - {p}
        g3, H, K = signed(t2, pr, leaf)
        h, k = H[2], K[2]
        g4, _, _ = signed(E, frozenset([q]), leaf)
        g5, _, _ = signed(H, frozenset([p]), leaf)
        g6, _, _ = signed(K, frozenset([q]), leaf)
        if not tri(leaf[q], h, f):
            return 0.0
        sq = 1 if CONTROL_NO_S else s(leaf[q], h, f)
        return g1 * g2 * g3 * g4 * g5 * g6 * F(leaf[q], leaf[p], leaf[r], f, e, h) * sq * F(h, leaf[q], leaf[d], z, f, k)
    # two chains of four leaves: through the trees of the pairs {a b}, {c d}
    a, b, c, d = sorted(leaves(t1))
    out = 0.0
    for e in range(abs(leaf[a] - leaf[b]), leaf[a] + leaf[b] + 1, 2):
        for f in range(abs(leaf[c] - leaf[d]), leaf[c] + leaf[d] + 1, 2):
            if tri(e, f, z):
                m = ((a, b, e), (c, d, f), z)
                out += _ov(t1, m, leaf) * _ov(m, t2, leaf)
    return out


def labelings(shape, leaf, root=None):
    """all labelled trees of a shape (nested pairs of positions), the root label fixed if given"""
    if isinstance(shape, int):
        return [shape]
    return [(x, y, z) for x in labelings(shape[0], leaf) for y in labelings(shape[1], leaf)
            for z in range(abs(lab(x, leaf) - lab(y, leaf)), lab(x, leaf) + lab(y, leaf) + 1, 2) if root in (None, z)]
