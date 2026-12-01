"""Generate the table of reduced elements <d^n v S L || a+ || d^(n-1) v0 S0 L0> for n = 1, ..., 7 (tables/cfp_d.json).

Independent of any published table: Slater determinants of the 10 d spin-orbitals, seniority states built as in
Lean (`Seniority`, `SeniorityConv`): a primitive state of seniority v is a highest-weight state of v electrons
killed by the pair annihilation operator Lambda, and the states of n electrons are Lambda+^((n-v)/2) applied to it,
normalized. For d shells the labels (n, v, S, L) are unique.

Convention (this fixes every sign):
  * orbitals |m_l m_s>, couplings and lowering operators with Condon-Shortley phases;
  * a primitive state has a positive coefficient on its first Slater determinant (orbitals in the order
    m_s = +1/2 first, then m_l = 2, 1, ..., -2; determinants as increasing tuples, compared lexicographically);
  * the reduced element is sqrt((2S+1)(2L+1)) <x, M_L = L, M_S = S | (a+ (x) x0)_(L S)>, the new electron coupled
    first (as `IsCfpN` in Lean). Then sum over parents of value^2 = n (2S+1)(2L+1).

Usage: python tools/gen_cfp_d.py [output]   (default: tables/cfp_d.json next to tools/). Standard library only.
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
# cg, lin, scale, ip, create, ann from the two-shell check
exec(open(os.path.join(HERE, "..", "checks", "check_general.py"), encoding="utf-8").read().split("def run(")[0])

NO = 10
mls = [4, 2, 0, -2, -4]   # doubled m_l
mss = [1, -1]             # doubled m_s


def orb(ml, ms):
    return (0 if ms == 1 else 5) + (2 - ml // 2)


def clean(o):
    return {k: x for k, x in o.items() if abs(x) > 1e-13}


def Lplus(v):
    o = {}
    for ms in mss:
        for ml in mls[1:]:
            m = ml // 2
            o = lin(o, create(orb(ml + 2, ms), ann(orb(ml, ms), v)), math.sqrt((2 - m) * (2 + m + 1)))
    return clean(o)


def Lminus(v):
    o = {}
    for ms in mss:
        for ml in mls[:-1]:
            m = ml // 2
            o = lin(o, create(orb(ml - 2, ms), ann(orb(ml, ms), v)), math.sqrt((2 + m) * (2 - m + 1)))
    return clean(o)


def Splus(v):
    o = {}
    for ml in mls:
        o = lin(o, create(orb(ml, 1), ann(orb(ml, -1), v)), 1.0)
    return clean(o)


def Sminus(v):
    o = {}
    for ml in mls:
        o = lin(o, create(orb(ml, -1), ann(orb(ml, 1), v)), 1.0)
    return clean(o)


def pair_coef(ml, ms):
    return cg(4, ml, 4, -ml, 0, 0) * cg(1, ms, 1, -ms, 0, 0)


def Pc(v):   # creation of an L = 0, S = 0 pair
    o = {}
    for ml in mls:
        for ms in mss:
            o = lin(o, create(orb(ml, ms), create(orb(-ml, -ms), v)), pair_coef(ml, ms))
    return clean(o)


def Pa(v):   # its adjoint
    o = {}
    for ml in mls:
        for ms in mss:
            o = lin(o, ann(orb(-ml, -ms), ann(orb(ml, ms), v)), pair_coef(ml, ms))
    return clean(o)


def dets(n, ML, MS):
    return [D for D in itertools.combinations(range(NO), n)
            if sum(mls[k % 5] for k in D) == ML and sum(1 if k < 5 else -1 for k in D) == MS]


def nullspace(ops, basis):
    """All x with sum_i x_i op(b_i) = 0 for every op (Gaussian elimination)."""
    imgs = [[op({b: 1.0}) for b in basis] for op in ops]
    keys = sorted(set(k for im in imgs for v in im for k in v))
    n = len(basis)
    M = [[imgs[o][i].get(k, 0) for i in range(n)] for o in range(len(ops)) for k in keys]
    M = [r for r in M if any(abs(x) > 1e-13 for x in r)]
    piv, r = [], 0
    for c in range(n):
        p = max(range(r, len(M)), key=lambda i: abs(M[i][c]), default=None)
        if p is None or abs(M[p][c]) < 1e-10:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and abs(M[i][c]) > 1e-14:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    sols = []
    for fc in [c for c in range(n) if c not in piv]:
        x = [0.0] * n
        x[fc] = 1.0
        for i, c in enumerate(piv):
            x[c] = -M[i][fc]
        sols.append({basis[i]: x[i] for i in range(n) if abs(x[i]) > 1e-13})
    return sols


def normalize(v):
    return scale(v, 1 / math.sqrt(ip(v, v)))


def primitive_states():
    prim = {}
    for v in range(6):
        for S2 in range(6):
            for L2 in range(0, 22, 2):
                B = dets(v, L2, S2)
                if not B:
                    continue
                sol = nullspace([Lplus, Splus, Pa], B)
                assert len(sol) <= 1, ("repeated label", v, S2, L2)
                if sol:
                    p = normalize(sol[0])
                    if p[min(p)] < 0:   # sign rule: first determinant positive
                        p = scale(p, -1.0)
                    prim[(v, S2, L2)] = p
    return prim


PRIM = primitive_states()


def state(n, v, S2, L2):
    p = PRIM[(v, S2, L2)]
    for _ in range((n - v) // 2):
        p = Pc(p)
    return normalize(p) if ip(p, p) > 1e-20 else None


@lru_cache(None)
def comps(n, v, S2, L2):
    """All (M_L, M_S) components, Condon-Shortley phases from the top."""
    res = {}
    cur = state(n, v, S2, L2)
    for MS in range(S2, -S2 - 2, -2):
        if MS < S2:
            cur = scale(Sminus(cur), 1 / math.sqrt((S2 + MS + 2) * (S2 - MS) / 4))
        res[(L2, MS)] = cur
        c2 = cur
        for ML in range(L2 - 2, -L2 - 2, -2):
            c2 = scale(Lminus(c2), 1 / math.sqrt((L2 + ML + 2) * (L2 - ML) / 4))
            res[(ML, MS)] = c2
    return res


def reduced(child, parent):
    (n, v, S2, L2), (n0, v0, S20, L20) = child, parent
    top = state(n, v, S2, L2)
    w = {}
    for (ML0, MS0), vec in comps(n0, v0, S20, L20).items():
        for ml in mls:
            for ms in mss:
                c = cg(4, ml, L20, ML0, L2, L2) * cg(1, ms, S20, MS0, S2, S2)
                if c != 0:
                    w = lin(w, create(orb(ml, ms), vec), c)
    return math.sqrt((S2 + 1) * (L2 + 1)) * ip(top, w)


def signed_square(x):
    """sign(x) x^2 as an exact fraction (the values are square roots of rationals)."""
    q = Fraction(x * x).limit_denominator(10 ** 6)
    assert abs(float(q) - x * x) < 1e-9, x
    return str(q if x > 0 else -q)


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "tables", "cfp_d.json")
    states = {n: sorted((v, S2, L2) for (v, S2, L2) in PRIM if v <= n and (n - v) % 2 == 0
                        and state(n, v, S2, L2) is not None) for n in range(8)}
    rows = []
    for n in range(1, 8):
        for x in states[n]:
            for x0 in states[n - 1]:
                if abs(x[1] - x0[1]) != 1 or abs(x[2] - x0[2]) > 4 or x[2] > x0[2] + 4:
                    continue
                val = reduced((n,) + x, (n - 1,) + x0)
                if abs(val) > 1e-9:
                    rows.append({"n": n, "child": list(x), "parent": list(x0), "value": val,
                                 "signed_square": signed_square(val)})
    desc = ("Reduced elements <d^n x || a+ || d^(n-1) x0> generated by tools/gen_cfp_d.py; labels [v, 2S, 2L] "
            "(seniority, doubled spin, doubled L); see the docstring there for the convention")
    with open(out, "w", encoding="utf-8", newline="\n") as f:   # one row per line
        f.write("{\n" + f' "description": {json.dumps(desc)},\n "l": 2,\n "states": {{\n')
        f.write(",\n".join(f'  "{n}": {json.dumps([list(x) for x in s])}' for n, s in states.items()))
        f.write("\n },\n \"cfp\": [\n" + ",\n".join("  " + json.dumps(r) for r in rows) + "\n ]\n}\n")
    json.load(open(out, encoding="utf-8"))
    print(f"{sum(len(s) for s in states.values())} states, {len(rows)} nonzero reduced elements -> {out}")


if __name__ == "__main__":
    main()
