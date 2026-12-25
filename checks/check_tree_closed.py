#!/usr/bin/env python3
"""The overlaps of coupling trees in closed form (tools/lstrees.py; docs/SHELL_ENGINE.md, section 24, item 6; hexpr R40,
item 3) against the contraction of the couplings (lfshell.tree_overlap).

 1. Every case of chain_patterns.json (75 two-electron, 3 one-electron): the trees of the chain shape, all inner labels
    and any root (kappa, any of the source tree's), against the source tree ((0 3)^k1 (1 2)^k2)^k (one electron:
    (0 1)^k), in space with O(3) and the real couplings B^t of section 24, item 1 (orbital l <= 2 on the leaves), and in
    spin (spins 1/2).
 2. The spin numbers of chain_patterns.json (root 0, 128 + 3): x |x| of the closed form equals the exact value_ssq.
 3. The chains of one case are an orthonormal basis: the sum of the squares over all chains of a shape is 1, l = 6 on
    every leaf, every root of the source tree up to rank 2.
 4. The four kinds of section 24, item 6: 6 cases with the same two pairs, 13 with two other pairs, 16 chains whose
    inner pair is a source pair, 40 whose inner pair is not.
Control (must fail): the exchange sign s(q, h, f) of the fourth kind left out.
Usage: python3 checks/check_tree_closed.py (numpy for B^t; about 1 min)
"""
import json
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lfshell as S  # noqa: E402
import lstrees as T  # noqa: E402
from check_fois_atom import TabO3  # noqa: E402

FAIL = []
PAT = json.load(open(os.path.join(ROOT, "tables", "lf", "chain_patterns.json"), encoding="utf8"))


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def shape(x):
    return x if isinstance(x, int) else (shape(x[0]), shape(x[1]))


def tree(x):
    return x if isinstance(x, int) else (tree(x[0]), tree(x[1]), x[2])


def half(t):
    return t if isinstance(t, int) else (half(t[0]), half(t[1]), t[2] // 2)


def source(n, lab):
    return ((0, 3, lab[0]), (1, 2, lab[1]), lab[2]) if n == 4 else (0, 1, lab[0])


def part1(rng, tab):
    print("1. every case, space (O(3), B^t) and spin, against the contraction")
    worst = cnt = nz = 0
    for c in PAT["two_electron"] + PAT["one_electron"]:
        sh = shape(c["shape"])
        n = len(c["pattern"])
        for rep in range(3):
            # space: orbital l on the leaves, doubled labels for lstrees, undoubled for TabO3
            leaf = [2 * rng.randint(0, 2) for _ in range(n)]
            srcs = [t for t in T.labelings(((0, 3), (1, 2)) if n == 4 else (0, 1), leaf)]
            src = rng.choice(srcs)
            for t in T.labelings(sh, leaf, T.lab(src, leaf)):
                a = T.overlap(t, src, leaf)
                b = S.tree_overlap(tab, half(t), half(src), [x // 2 for x in leaf])
                worst = max(worst, abs(a - b))
                cnt += 1
                nz += abs(b) > 1e-9
            one = [1] * n
            src = rng.choice(T.labelings(((0, 3), (1, 2)) if n == 4 else (0, 1), one))
            for t in T.labelings(sh, one, T.lab(src, one)):
                a = T.overlap(t, src, one)
                b = S.tree_overlap(S.SPIN, t, src, one)
                worst = max(worst, abs(a - b))
                cnt += 1
                nz += abs(b) > 1e-9
    ok(f"{len(PAT['two_electron'])} + {len(PAT['one_electron'])} cases: {cnt} trees ({nz} not zero), error {worst:.1e}",
       worst < 1e-12 and nz > 0)
    return cnt


def part2():
    print("2. the spin numbers of chain_patterns.json")
    worst = cnt = 0
    for c in PAT["two_electron"] + PAT["one_electron"]:
        n = len(c["pattern"])
        src = source(n, [0, 0, 0])
        for e in c["spin"]:
            x = T.overlap(tree(e["tree"]), src, [1] * n)
            worst = max(worst, abs(x * abs(x) - float(Fraction(e["value_ssq"]))))
            cnt += 1
    ok(f"{cnt} spin numbers of the file (128 + 3), x |x| against value_ssq, error {worst:.1e}", cnt == 131 and worst < 1e-12)


def part3():
    print("3. sum of the squares over the chains, l = 6")
    worst = cnt = 0
    leaf = [12] * 4
    for c in PAT["two_electron"]:
        sh = shape(c["shape"])
        for src in T.labelings(((0, 3), (1, 2)), leaf):
            if src[2] > 4 or src[0][2] > 6 or src[1][2] > 6:
                continue
            ss = sum(T.overlap(t, src, leaf) ** 2 for t in T.labelings(sh, leaf, src[2]))
            worst = max(worst, abs(ss - 1))
            cnt += 1
    ok(f"75 shapes, {cnt} source trees (roots 0, 1, 2): |sum - 1| <= {worst:.1e}", worst < 1e-12)


def part4():
    print("4. the four kinds of the shapes")
    pairs = {frozenset([0, 3]), frozenset([1, 2])}
    kinds = {"same pairs": 0, "other pairs": 0, "inner pair a source pair": 0, "inner pair not a source pair": 0}
    for c in PAT["two_electron"]:
        t = shape(c["shape"])
        sp = {T.leaves(t[0]), T.leaves(t[1])}
        if sp == pairs:
            kinds["same pairs"] += 1
        elif all(len(x) == 2 for x in sp):
            kinds["other pairs"] += 1
        else:
            tr = t[0] if len(T.leaves(t[0])) == 3 else t[1]
            pr = next(T.leaves(x) for x in tr if len(T.leaves(x)) == 2)
            kinds["inner pair a source pair" if pr in pairs else "inner pair not a source pair"] += 1
    ok(f"{kinds}", list(kinds.values()) == [6, 13, 16, 40])


def control(rng, tab):
    T.CONTROL_NO_S = True
    worst = 0
    try:
        for c in PAT["two_electron"]:
            sh = shape(c["shape"])
            for rep in range(2):
                leaf = [2 * rng.randint(1, 2) for _ in range(4)]
                src = rng.choice(T.labelings(((0, 3), (1, 2)), leaf))
                for t in T.labelings(sh, leaf, src[2]):
                    b = S.tree_overlap(tab, half(t), half(src), [x // 2 for x in leaf])
                    worst = max(worst, abs(T.overlap(t, src, leaf) - b))
    finally:
        T.CONTROL_NO_S = False
    ok(f"control: s(q, h, f) left out, error {worst:.2f} (must be > 0.1)", worst > 0.1)


def main():
    t0 = time.time()
    rng = random.Random(40)
    tab = TabO3()
    part1(rng, tab)
    part2()
    part3()
    part4()
    control(rng, tab)
    print(f"{time.time() - t0:.0f} s")
    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
