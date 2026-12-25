"""The closed form of the couplings of C_inf_v and D_inf_h for every Lambda (tools/lflinear.py; request R2)
against tables/lf/Cinfv.json and beyond it. Standard library only.

 1. every coupling of Cinfv.json (Lambda <= 8) is the closed form, entry by entry (the gauge is the identity);
    the table has no coupling that C_inf_v does not have, and lacks exactly those with Lambda(z) > 8;
 2. every 6-Gamma block of Cinfv.json (Lambda <= 4) from the closed form; 9-Gamma against `lftab.nine_block`;
 3. the closed form intertwines the continuous group (random angles, with and without the reflection), is
    isometric and complete, for Lambda up to 40;
 4. beyond the table: the 6-Gamma is orthogonal and satisfies the pentagon (Lambda up to 12, samples);
 5. D_inf_h: the couplings of Dinfh.json through `lftab.expand_parity`;
 6. the truncation: in C_25v the first product that differs from C_inf_v is Lambda + Lambda' = 13
    (E_a (x) E_b contains E_(25 - a - b) instead of E_(a+b)); with the labels of the table (Lambda <= 8) every
    coupling it lists is one of C_inf_v, and 6-Gamma blocks need all intermediate Lambda <= 8.
Usage: python checks/check_linear_closed.py
"""
import itertools
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402
import lflinear as LL  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        print("  FAIL", tag, msg)


def main():
    print("== the linear groups in closed form")
    rng = random.Random(7)
    t = S.load_group("Cinfv")
    G = S.Grp(t)
    Lin = LL.Linear()
    labels = G.labels
    # 1
    for x in labels:
        for y in labels:
            prods = Lin.products(x, y)
            for z in prods:
                if Lin.lam(z) > 8:
                    check("1 couplings beyond Lambda 8 are absent from the table", not G.cgs(x, y, z) if z in labels
                          else True)
                    continue
                A, B = G.cgs(x, y, z), Lin.cgs(x, y, z)
                check("1 coupling of the table = closed form", len(A) == 1 and L.maxdiff(A[0], B[0]) < 1e-12,
                      f"{x} {y} {z}")
            for z in labels:
                if z not in prods:
                    check("1 no other coupling in the table", not G.cgs(x, y, z), f"{x} {y} {z}")
    # 2
    for s in t["six"]:
        a, b, c, d = s["abcd"]
        for i, (e, _, _) in enumerate(s["left"]):
            for j, (f, _, _) in enumerate(s["right"]):
                v = S.six_entry(Lin, a, b, c, d, e, f)
                check("2 6-Gamma of the table = closed form", abs(v - complex(s["F"][i][j]).real) < 1e-12,
                      f"{s['abcd']} {e} {f}")
    dim = {x: G.dim(x) for x in labels}
    for _ in range(25):
        a, b, c, d = (rng.choice(labels[:6]) for _ in range(4))
        gs = [g for e in Lin.products(a, b) for f in Lin.products(c, d) for g in Lin.products(e, f) if g in labels]
        if not gs:
            continue
        g = rng.choice(gs)
        left, right, N = L.nine_block(dim, labels, t["_cg"], a, b, c, d, g)
        for i, (e, f, _, _, _) in enumerate(left):
            for j, (h, k, _, _, _) in enumerate(right):
                v = S.nine_entry(Lin, a, b, c, d, g, e, f, h, k)
                check("2 9-Gamma (lftab.nine_block) = closed form", abs(v - complex(N[i][j]).real) < 1e-10)
    # 3
    big = ["Sigma+", "Sigma-"] + [Lin.name("E", n) for n in list(range(1, 14)) + [17, 25, 40]]
    for x in big:
        for y in big:
            dx, dy = Lin.dim(x), Lin.dim(y)
            tot = 0
            cols = []
            for z in Lin.products(x, y):
                B = Lin.cgs(x, y, z)[0]
                tot += Lin.dim(z)
                cols += list(zip(*B))
                for _ in range(3):
                    al, rf = rng.uniform(0, 7), rng.random() < 0.5
                    lhs = L.mm(L.kron(Lin.rep(x, al, rf), Lin.rep(y, al, rf)), B)
                    rhs = L.mm(B, Lin.rep(z, al, rf))
                    check("3 intertwines the continuous group", L.maxdiff(lhs, rhs) < 1e-12, f"{x} {y} {z}")
            gram = [[sum(p * q for p, q in zip(u, v)) for v in cols] for u in cols]
            check("3 isometric and complete", tot == dx * dy and L.maxdiff(gram, L.ident(tot)) < 1e-12, f"{x} {y}")
    # 4
    pool = ["Sigma+", "Sigma-"] + [Lin.name("E", n) for n in range(1, 13)]
    for _ in range(300):
        a, b, c = (rng.choice(pool) for _ in range(3))
        ds = sorted({d for e in Lin.products(a, b) for d in Lin.products(e, c)})
        d = rng.choice(ds)
        es = [e for e in Lin.products(a, b) if d in Lin.products(e, c)]
        fs = [f for f in Lin.products(b, c) if d in Lin.products(a, f)]
        F = [[S.six_entry(Lin, a, b, c, d, e, f) for f in fs] for e in es]
        check("4 6-Gamma orthogonal beyond the table",
              len(es) == len(fs) and L.maxdiff(L.mm(F, [list(r) for r in zip(*F)]), L.ident(len(es))) < 1e-12)
        check("4 6-Gamma values are 0, +-1/2, +-1/sqrt 2, +-1",
              all(min(abs(abs(v) - w) for w in (0, 0.5, LL.R2, 1)) < 1e-12 for r in F for v in r))
    for _ in range(60):                      # pentagon: ((ab)c)d -> a(b(cd)) two ways
        a, b, c, d = (rng.choice(pool) for _ in range(4))
        zs = sorted({z for e in Lin.products(a, b) for f in Lin.products(e, c) for z in Lin.products(f, d)})
        z = rng.choice(zs)
        for e in Lin.products(a, b):
            for f in Lin.products(e, c):
                if z not in Lin.products(f, d):
                    continue
                for g in Lin.products(c, d):
                    for h in Lin.products(b, g):
                        if z not in Lin.products(a, h):
                            continue
                        direct = S.tree_overlap(Lin, (((0, 1, e), 2, f), 3, z), (0, (1, (2, 3, g), h), z), [a, b, c, d])
                        comp = 0.0
                        for w in Lin.products(b, c):
                            if f not in Lin.products(a, w) or h not in Lin.products(w, d):
                                continue
                            comp += (S.six_entry(Lin, a, b, c, f, e, w) * S.six_entry(Lin, a, w, d, z, f, h)
                                     * S.six_entry(Lin, b, c, d, h, w, g))
                        check("4 pentagon beyond the table", abs(direct - comp) < 1e-12)
    # 5
    td = S.load_group("Dinfh")
    Gd, Ld = S.Grp(td), LL.Linear(inversion=True)
    for (x, y, z), Bs in td["_cg"].items():
        check("5 D_inf_h coupling = closed form", L.maxdiff(Bs[0], Ld.cgs(x, y, z)[0]) < 1e-12, f"{x} {y} {z}")
    check("5 D_inf_h labels", set(Gd.labels) == {Ld.name(k, n, p) for p in "gu" for k, n in
                                                [("+", 0), ("-", 0)] + [("E", n) for n in range(1, 9)]})
    # 6: the characters of C_25v
    n = 25
    def chi(lam, k):                  # the character of E_lam on the rotation by 2 pi k / n
        return 2 * math.cos(2 * math.pi * lam * k / n)
    first = None
    for a in range(1, 13):
        for b in range(a, 13):
            # multiplicity of E_c (c = 1..12) in E_a (x) E_b restricted to the rotations and reflections of C_25v
            got = [c for c in range(1, 13)
                   if round(sum(chi(a, k) * chi(b, k) * chi(c, k) for k in range(n)) / (2 * n)) == 1]
            want = sorted({abs(a - b), a + b} - {0})
            if got != want and first is None:
                first = (a, b, got, want)
    check("6 C_25v differs from C_inf_v first at Lambda + Lambda' = 13",
          first is not None and first[0] + first[1] == 13 and (25 - 13) in first[2], str(first))
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
