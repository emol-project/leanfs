#!/usr/bin/env python3
"""Core holes: the symbolic CI of M96 (hexpr R32, item 3; docs/SHELL_ENGINE.md sections 2, 9 and 27; Lean SymCore;
notes/PLAN_symbolic_20261217_ja.md, step 4b). Standard library only.

Spaces: core shells of every irrep, active shells, external shells of every irrep; CSFs with at most two core holes and
at most two external electrons.

(a) Every coefficient of H of a pair from one symbolic pair: the core shells closed in both CSFs dropped (SymCore.core_ham),
    the pattern taken on the shells that occur in the pair, closed shells without order (same_pattern_closed), 4 core
    and 4 external symbolic shells of every irrep; the labels moved by position with the sign of section 5, the labels on
    the dropped shells from h_eff and E_core of section 9. C1 (two spaces), C3v. Controls (must fail): h_eff left out,
    its exchange term left out, the sign of the representative left out (C3v only; C1 does not see it).
(b) The pairs of (internal, external) overlap patterns, transposition identified: 585 by the rules, 337 of them move at
    most two electrons; in C1 with 4 + 4 symbolic shells exactly those 337 have a coefficient.
(c) A core shell cut on the hole side (SymCore.val_cut_ge, trough_six): the six products between states with at most N
    holes, made from the states with at most N + 2 holes, are those of the whole shell, exactly (p, d; N = 1, 2).
    Controls: from N + 1 holes CCAA differs and nothing else; from N holes CA, CCA, CAA and CCAA differ.
(d) How a program gets h_eff and E_core of a pair without a sum over the whole core (section 27): from the core all
    closed, h_eff(K) = h^I - (the terms of the core shells P of the pair) and E_core(K) = E^I - E_P[h_eff(K)], against
    section 9 summed over K directly, with random integrals (C3v, O).
Usage: python3 checks/check_core.py (about 4 min)
"""
import collections
import itertools
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import check_pattern as CP  # noqa: E402
import check_shell_ham as H  # noqa: E402
import gen_csfme as GC  # noqa: E402
import lfshell as S  # noqa: E402
import lsn  # noqa: E402

TOL = 1e-9
FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


# ---------------------------------------------------------------- (a)
class Core(CP.Sp):
    """core shells (ncore of every irrep), active shells, external shells (next_ of every irrep)"""
    def __init__(self, group, core, act, ext, ncore, next_):
        super().__init__(group, [g for g in core for _ in range(ncore)] + act + [g for g in ext for _ in range(next_)], [], 0)
        self.n0, self.n1 = ncore * len(core), ncore * len(core) + len(act)
        self.full = [2 * d for d in self.sp.d]
        self.st = [{(st.n, st.label): st for l in S.shell_states(self.sp, k).values() for st in l} for k in range(self.N)]

    def part(self, k):
        return 0 if k < self.n0 else 1 if k < self.n1 else 2

    def csfs(self, nel, Gam, S2):
        G, out = self.sp.G, []

        def rec(k, ch, n, h, e):
            if h > 2 or e > 2 or n > nel:
                return
            if k == self.N:
                if n == nel and ch[-1][1:] == (Gam, S2):
                    out.append(tuple(ch))
                return
            p = self.part(k)
            for st in self.st[k].values():
                a = (n + st.n, h + (self.full[k] - st.n if p == 0 else 0), e + (st.n if p == 2 else 0))
                if not ch:
                    rec(1, [(st, st.Gam, st.S2)], *a)
                    continue
                _, g0, s0 = ch[-1]
                for g in G.products(st.Gam, g0):
                    for s in S.SPIN.products(st.S2, s0):
                        rec(k + 1, ch + [(st, g, s)], *a)
        rec(0, [], 0, 0, 0)
        return out


def pattern(sp, b, k):
    """(the pattern, the shells of the pair, the core shells closed in both). A closed or empty shell has no coupling."""
    K = [c for c in range(sp.n0) if b[c][0].n == k[c][0].n == sp.full[c]]
    X = [x for x in range(sp.N) if x not in K and (sp.part(x) <= 1 or b[x][0].n or k[x][0].n)]

    def row(c, x):
        n = c[x][0].n
        return (n, c[x][0].label) + (() if n in (0, sp.full[x]) else tuple(c[x][1:]))
    return tuple((sp.part(x), sp.sp.gam[x], row(b, x), row(k, x)) for x in X), X, K


def place(sym, rows):
    """the symbolic shells of the positions: the i-th of its kind"""
    used, out = collections.Counter(), []
    for p, g, *_ in rows:
        kind = (p, None if p == 1 else g)
        out.append([x for x in range(sym.N) if sym.part(x) == p and (p == 1 or sym.sp.gam[x] == g)][used[kind]])
        used[kind] += 1
    return out


def chain(sym, pos, rows, which):
    at, ch, cur = dict(zip(pos, rows)), [], (sym.sp.G.unit, 0)
    for x in range(sym.N):
        r = at[x][which] if x in at else None
        if r and len(r) == 4:
            cur = r[2:]
        ch.append((sym.st[x][r[:2]] if r else next(s for s in sym.st[x].values() if s.n == 0),) + tuple(cur))
    return tuple(ch)


def predict(act, sym, cache, b, k, heff=True, exch=True, sgn=True):
    rows, X, K = pattern(act, b, k)
    pos = place(sym, rows)
    if rows not in cache:
        cache[rows] = sym.coef(chain(sym, pos, rows, 2), chain(sym, pos, rows, 3))
    pi, sp, G, d, w = dict(zip(pos, X)), act.sp, act.sp.G, act.sp.d, collections.defaultdict(float)

    def two(a, c, e, f, kap, v):
        r, s = GC.representative(sp, a, c, e, f, kap)
        w[r] += v * (s if sgn else 1)

    def sw(a, c, kap):
        return S.swap_sign(G, sp.gam[a], sp.gam[c], kap)
    for r, v in cache[rows].items():
        if len(r) > 2:
            two(*(pi[x] for x in r[:4]), r[4], v)
            continue
        a, e = pi[r[0]], pi[r[1]]
        w[(max(a, e), min(a, e))] += v
        for c in K if heff else ():
            two(a, e, c, c, G.unit, 2 * math.sqrt(d[c] / d[a]) * v)
            for kap in G.products(sp.gam[a], sp.gam[c]) if exch else ():
                two(a, c, c, e, kap, -sw(a, c, kap) * G.dim(kap) / d[a] * v)
    if b == k:
        for i, c in enumerate(K):
            w[(c, c)] += 2 * d[c]
            two(c, c, c, c, G.unit, 2 * d[c])
            for kap in G.products(sp.gam[c], sp.gam[c]):
                two(c, c, c, c, kap, -sw(c, c, kap) * G.dim(kap))
            for c2 in K[i + 1:]:
                two(c, c, c2, c2, G.unit, 4 * math.sqrt(d[c] * d[c2]))
                for kap in G.products(sp.gam[c], sp.gam[c2]):
                    two(c, c2, c2, c, kap, -2 * sw(c, c2, kap) * G.dim(kap))
    return {r: v for r, v in w.items() if abs(v) > TOL}


def differ(a, b):
    return any(abs(a.get(r, 0) - b.get(r, 0)) > 1e-8 for r in set(a) | set(b))


def part_a():
    rng, tot = random.Random(7), collections.Counter()
    for group, core, act_, ext, ncore, next_, nel, Gam, S2, sample in (
            ("C1", ["A"], ["A"], ["A"], 5, 3, 11, "A", 1, 1500),
            ("C1", ["A"], ["A"], ["A"], 3, 2, 8, "A", 0, 1500),
            ("C3v", ["A1", "E"], ["A1"], ["E"], 2, 1, 13, "A1", 1, 400)):
        t0 = time.time()
        act, sym = Core(group, core, act_, ext, ncore, next_), Core(group, core, act_, ext, 4, 4)
        cs, cache, res = act.csfs(nel, Gam, S2), {}, collections.Counter()
        for _ in range(sample):
            b, k = rng.choice(cs), rng.choice(cs)
            if rng.random() < .05:
                k = b
            got = act.coef(b, k)
            res["pairs"] += 1
            res["not zero"] += bool(got)
            res["diagonal"] += b == k
            res["differ"] += differ(predict(act, sym, cache, b, k), got)
            if got:
                for name, o in (("no h_eff", "heff"), ("no exchange", "exch"), ("no sign", "sgn")):
                    res[name] += differ(predict(act, sym, cache, b, k, **{o: False}), got)
                res["sign: pairs"] += group != "C1"
                res["sign: differ"] += group != "C1" and differ(predict(act, sym, cache, b, k, sgn=False), got)
        for x, v in res.items():
            tot[x] += v
        print(f"  {group} core {'.'.join(core)}*{ncore}, active {'.'.join(act_)}, external {'.'.join(ext)}*{next_}, "
              f"{nel} electrons, {Gam} 2S = {S2}: {len(cs)} CSFs, {len(cache)} patterns; "
              + ", ".join(f"{x} {v}" for x, v in res.items()) + f"; {time.time() - t0:.0f} s", flush=True)
    ok(f"(a) {tot['pairs']} pairs ({tot['not zero']} not zero, {tot['diagonal']} diagonal): {tot['differ']} differ",
       tot["pairs"] >= 3000 and tot["not zero"] > 1500 and tot["differ"] == 0)
    ok(f"control, h_eff left out: {tot['no h_eff']} of {tot['not zero']} differ", tot["no h_eff"] > 200)
    ok(f"control, the exchange term of h_eff left out: {tot['no exchange']} differ", tot["no exchange"] > 200)
    ok(f"control, the sign of the representative left out (C3v): {tot['sign: differ']} of {tot['sign: pairs']} differ",
       tot["sign: differ"] > 10)


# ---------------------------------------------------------------- (b)
OCC = [(), (1,), (2,), (1, 1)]


def matchings(b, k):
    """order-keeping identifications of the shells of two chains"""
    out = []
    for r in range(min(len(b), len(k)) + 1):
        for I in itertools.combinations(range(len(b)), r):
            for J in itertools.combinations(range(len(k)), r):
                out.append(tuple(zip(I, J)))
    return out


def tr(x):
    return (x[1], x[0], tuple(sorted((j, i) for i, j in x[2])))


def canon(i, e):
    return min((i, e), (tr(i), tr(e)))


def moved(x, sign):
    """the electrons that move: sign -1 for holes"""
    b, k, m = x
    mi = dict(m)
    mk = {j for _, j in m}
    d = [b[i] - (k[mi[i]] if i in mi else 0) for i in range(len(b))] + [-k[j] for j in range(len(k)) if j not in mk]
    return [sign * v for v in d]


def at_most_two(key):
    d = moved(key[0], -1) + moved(key[1], 1)
    return max(sum(v for v in d if v > 0), -sum(v for v in d if v < 0)) <= 2


def types(rows, p, full):
    """the overlap pattern of one part: holes (core) or electrons (external) of bra and ket, and the coincidences"""
    sel = [i for i, r in enumerate(rows) if r[0] == p]
    f = (lambda x, n: full[x] - n) if p == 0 else (lambda x, n: n)
    R = [(f(i, rows[i][2][0]), f(i, rows[i][3][0])) for i in sel]
    B = [i for i, r in enumerate(R) if r[0]]
    K = [i for i, r in enumerate(R) if r[1]]
    return (tuple(R[i][0] for i in B), tuple(R[i][1] for i in K),
            tuple((x, y) for x, i in enumerate(B) for y, j in enumerate(K) if i == j))


def part_b():
    t0 = time.time()
    rule = {canon((ib, ik, m), (eb, ek, q)) for ib in OCC for ik in OCC for m in matchings(ib, ik)
            for eb in OCC for ek in OCC for q in matchings(eb, ek)}
    two = {x for x in rule if at_most_two(x)}
    ok(f"(b) pairs of (internal, external) patterns by the rules: {len(rule)} (585), at most two electrons moved: "
       f"{len(two)} (337)", len(rule) == 585 and len(two) == 337)
    sym = Core("C1", ["A"], ["A"], ["A"], 4, 4)
    seen, occurs = set(), set()
    for nel, S2 in ((8, 0), (10, 0), (9, 1), (8, 2), (10, 2), (9, 3)):
        todo = {}
        for b in sym.csfs(nel, "A", S2):
            for k in sym.csfs(nel, "A", S2):
                rows = pattern(sym, b, k)[0]
                full = {i: 2 for i in range(len(rows))}
                x = canon(types(rows, 0, full), types(rows, 2, full))
                occurs.add(x)
                if x not in seen:
                    todo.setdefault(x, {}).setdefault(rows, (b, k))
        for x, l in todo.items():
            for b, k in list(l.values())[:40]:
                if sym.coef(b, k):
                    seen.add(x)
                    break
    ok(f"(b) C1 with 4 core, 1 active and 4 external shells: {len(occurs)} pairs of patterns occur (all in the rules: "
       f"{occurs <= rule}), {len(seen)} have a coefficient, and they are the {len(two)} that move at most two electrons "
       f"({time.time() - t0:.0f} s)", occurs <= rule and seen == two)


# ---------------------------------------------------------------- (c)
def part_c():
    src = open(os.path.join(HERE, "check_cut.py"), encoding="utf8").read()
    env = {"lsn": lsn}
    exec(src[src.index("def six("):src.index("def cut_vs_whole")], env)
    six, DN = env["six"], env["DN"]
    for l, N in ((1, 1), (1, 2), (2, 1), (2, 2)):
        M = 4 * l + 2
        T, R = lsn.shell(l, M)
        whole = six(l, lsn.creation(R), lsn.annihilation(l, R))
        res = {}
        for m in (2, 1, 0):
            Rc = {k: v for k, v in R.items() if k[0] - 1 >= M - N - m}
            cut = six(l, lsn.creation(Rc), lsn.annihilation(l, Rc))
            r = res.setdefault(m, collections.defaultdict(lambda: [0, 0]))
            for key, P in whole.items():
                if key[0] == "AC":
                    continue
                keep = lambda P: {q: v for q, v in P.items() if q[0] >= M - N and q[0] + DN[key[0]] >= M - N}
                w, c = keep(P), keep(cut.get(key, {}))
                r[key[0]][0] += len(set(w) | set(c))
                r[key[0]][1] += sum(w.get(q) != c.get(q) for q in set(w) | set(c))
        bad = lambda m: {k for k, v in res[m].items() if v[1]}
        ok(f"(c) {'spdf'[l]} with at most {N} holes: from {N} + 2 holes {sum(v[0] for v in res[2].values())} elements, "
           f"{sum(v[1] for v in res[2].values())} differ", not bad(2) and sum(v[0] for v in res[2].values()) > 0)
        ok(f"   control: from {N} + 1 holes {sorted(bad(1))} differ, from {N} holes {sorted(bad(0))}",
           bad(1) == {"CCAA"} and bad(0) == {"CA", "CCA", "CAA", "CCAA"})


# ---------------------------------------------------------------- (d)
def part_d():
    rng = random.Random(11)
    worst, n = 0.0, 0
    for group, gammas in (("C3v", ["E", "A1", "E", "A1", "E"]), ("O", ["T2", "E", "A1", "T1"])):
        sp = S.Space(S.load_group(group), gammas)
        G, d, A1 = sp.G, sp.d, sp.G.unit
        h, g, pos = H.random_integrals(sp, rng)
        hred, X = H.reduced_integrals(sp, h, g, pos)
        sw = lambda a, c, kap: S.swap_sign(G, gammas[a], gammas[c], kap)

        def term(a, b, c):
            if gammas[a] != gammas[b]:
                return 0.0
            v = 2 * math.sqrt(d[c] / d[a]) * X[(a, b, c, c, A1)]
            return v - sum(sw(a, c, kap) * G.dim(kap) / d[a] * X[(a, c, c, b, kap)] for kap in G.products(gammas[a], gammas[c]))

        def heff(K, a, b, h1=None):
            return (h1 or hred).get((a, b), 0.0) + sum(term(a, b, c) for c in K)

        def ecore(K, h1):
            e = 0.0
            for c in K:
                e += 2 * d[c] * h1[(c, c)] + 2 * d[c] * X[(c, c, c, c, A1)]
                e -= sum(sw(c, c, kap) * G.dim(kap) * X[(c, c, c, c, kap)] for kap in G.products(gammas[c], gammas[c]))
            for c, c2 in itertools.combinations(K, 2):
                e += 4 * math.sqrt(d[c] * d[c2]) * X[(c, c, c2, c2, A1)]
                e -= 2 * sum(sw(c, c2, kap) * G.dim(kap) * X[(c, c2, c2, c, kap)] for kap in G.products(gammas[c], gammas[c2]))
            return e
        I = list(range(sp.N))
        hI = {(a, b): heff(I, a, b) for a in I for b in I if gammas[a] == gammas[b]}
        EI = ecore(I, hred)
        for r in range(sp.N + 1):
            for P in itertools.combinations(I, r):
                K = [c for c in I if c not in P]
                hK = {(a, b): heff(K, a, b) for a in I for b in I if gammas[a] == gammas[b]}
                sub = {(a, b): hI[(a, b)] - sum(term(a, b, c) for c in P) for (a, b) in hK}
                worst = max(worst, max(abs(sub[x] - hK[x]) for x in hK), abs(EI - ecore(P, hK) - ecore(K, hred)))
                n += 1
    ok(f"(d) h_eff and E_core from the whole core minus the shells of the pair: {n} choices of P, largest difference "
       f"{worst:.1e}", n > 40 and worst < 1e-10)


def main():
    t0 = time.time()
    print("== (a) every coefficient from one symbolic pair, the closed core dropped")
    part_a()
    print("== (b) the patterns of M96")
    part_b()
    print("== (c) a core shell cut on the hole side")
    part_c()
    print("== (d) h_eff and E_core by subtraction")
    part_d()
    print(f"{time.time() - t0:.0f} s")
    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
