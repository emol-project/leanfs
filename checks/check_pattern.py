#!/usr/bin/env python3
"""Symbolic orbitals: patterns of pairs of CSFs (hexpr R32; docs/SHELL_ENGINE.md section 27; Lean SymPattern;
notes/PLAN_symbolic_20261217_ja.md, step 4a, checks (iii) and (iv) for the external shells). Standard library only.

Spaces: internal shells, then n external shells of every irrep, grouped by irrep, at most two external electrons.
The pattern of a pair (SymPattern.pat): the internal part, the states of the non-empty external shells of bra and ket
in their order, and which of them coincide.

(iii) From the space with 4 external shells of every irrep, one coefficient per pattern; every label written in the
      positions of that pair, moved to the positions of a pair of the space with n external shells, times the sign of
      the representative (section 5): this must be every coefficient of H of that pair, nothing else. C1 (all pairs),
      C3v (sampled). Every label of a coefficient lies on the shells of the pair (SymPattern.word_zero).
(iv)  The external overlap patterns that occur against the list of section 4 of the plan (SE 27, item 4): C1 21 of 21,
      C3v (A1, E) 67 of 69, C-inf-v (Sigma+, Pi) 65 of 69; the missing ones are exactly those that move two external
      electrons from two shells into two other shells with no common irrep in the two products (selection rule).
Controls (must fail): the sign of the representative left out (C3v); the coefficients of another pattern with the same
states and other coincidences.
Usage: python3 checks/check_pattern.py (about 3 min)
"""
import collections
import itertools
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lffois as F  # noqa: E402
import gen_csfme as GC  # noqa: E402
import lfshell as S  # noqa: E402
import check_shell_ham as H  # noqa: E402

TOL = 1e-9
FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


class Sp(F.Fois):
    """internal shells, then next[i] external shells of every irrep ext[i], grouped by irrep"""
    def __init__(self, group, inn, ext, n):
        super().__init__(group, inn + [g for g in ext for _ in range(n)])
        self.ni, self.N = len(inn), self.sp.N
        self.by = None

    def labels(self, nel, Gam, S2, next_=2):
        sts = [[(m, st) for m, l in sorted(S.shell_states(self.sp, k).items()) for st in l] for k in range(self.N)]
        G, out = self.sp.G, []

        def rec(k, ch, n, e):
            if k == self.N:
                if n == nel and ch[-1][1:] == (Gam, S2):
                    out.append(ch)
                return
            for m, st in sts[k]:
                e2 = e + (m if k >= self.ni else 0)
                if n + m > nel or e2 > next_:
                    continue
                if not ch:
                    rec(1, [(st, st.Gam, st.S2)], m, e2)
                    continue
                _, g0, s0 = ch[-1]
                for g in G.products(st.Gam, g0):
                    for s in S.SPIN.products(st.S2, s0):
                        rec(k + 1, ch + [(st, g, s)], n + m, e2)
        rec(0, [], 0, 0)
        return out

    def coef(self, bra, ket):
        if self.by is None:
            self.by = collections.defaultdict(list)
            for rep, c, per in self.terms():
                d = [0] * self.N
                for s, v in per.items():
                    d[s] += v[0].count("C") - v[0].count("A")
                self.by[tuple(d)].append((rep, c, per))
        acc = {}
        for rep, c, per in self.by.get(tuple(b[0].n - k[0].n for b, k in zip(bra, ket)), ()):
            v = H.chain_reduced(self.sp, self.group, per, bra, ket)
            if v:
                acc[rep] = acc.get(rep, 0.0) + c * v
        return {r: v for r, v in acc.items() if abs(v) > TOL}

    def split(self, c):
        """(key of the internal part, the non-empty external shells, (kind, state, couplings) of each)"""
        x = [k for k in range(self.ni, self.N) if c[k][0].n]
        return tuple((s.label, g, t) for s, g, t in c[:self.ni]), x, tuple((self.sp.gam[k], c[k][0].n, c[k][0].label, c[k][1], c[k][2]) for k in x)


def pattern(sp, bra, ket):
    ib, xb, sb = sp.split(bra); ik, xk, sk = sp.split(ket)
    t = tuple((i, j) for i, p in enumerate(xb) for j, q in enumerate(xk) if p == q)
    return (ib, sb, ik, sk, t), xb, xk


def outer(key):
    """the external overlap pattern alone, bra and ket not distinguished"""
    _, sb, _, sk, t = key
    b, k = tuple(x[:2] for x in sb), tuple(x[:2] for x in sk)
    return min((b, k, t), (k, b, tuple(sorted((j, i) for i, j in t))))


def count(kinds):
    """all patterns by the rules: at most two electrons, grouped by irrep"""
    B = [()] + [((x, m),) for x in kinds for m in (1, 2)] + [((x, 1), (y, 1)) for i, x in enumerate(kinds) for y in kinds[i:]]
    out = set()
    for b in B:
        for k in B:
            for r in range(3):
                for I in itertools.combinations(range(len(b)), r):
                    for J in itertools.combinations(range(len(k)), r):
                        if all(b[i][0] == k[j][0] for i, j in zip(I, J)):
                            t = tuple(zip(I, J)); out.add(min((b, k, t), (k, b, tuple(sorted((j, i) for i, j in t)))))
    return out


def move(sp, co, pi, sign=True):
    """the coefficients with the labels moved by pi (positions of the symbolic pair -> shells of the actual space)"""
    want = {}
    for r, v in co.items():
        n = 2 if len(r) == 2 else 4
        if any(x not in pi for x in r[:n]):
            return None                       # a label off the shells of the pair
        if n == 2:
            r2, s = (max(pi[r[0]], pi[r[1]]), min(pi[r[0]], pi[r[1]])), 1
        else:
            r2, s = GC.representative(sp, *(pi[x] for x in r[:4]), r[4])
        want[r2] = want.get(r2, 0.0) + (s if sign else 1) * v
    return want


def differ(a, b):
    return any(abs(a.get(r, 0) - b.get(r, 0)) > TOL for r in set(a) | set(b))


def expand(group, inn, ext, nel, Gam, S2, n, sample, rng, tot):
    t0 = time.time()
    act, sym = Sp(group, inn, ext, n), Sp(group, inn, ext, 4)
    cs, rep = sym.labels(nel, Gam, S2), {}
    for b in cs:
        for k in cs:
            key, xb, xk = pattern(sym, b, k)
            rep.setdefault(key, (b, k, xb, xk))
    ca = act.labels(nel, Gam, S2)
    pairs = [(b, k) for b in ca for k in ca] if not sample else [(rng.choice(ca), rng.choice(ca)) for _ in range(sample)]
    co, res = {}, collections.Counter()
    others = collections.defaultdict(list)
    for key in rep:
        others[key[:4]].append(key)
    for b, k in pairs:
        key, xb, xk = pattern(act, b, k)
        if key not in rep:
            res["no pattern"] += 1
            continue
        if key not in co:
            co[key] = sym.coef(*rep[key][:2])
        _, _, yb, yk = rep[key]
        pi = {i: i for i in range(act.ni)}
        pi.update(zip(yb, xb))
        pi.update(zip(yk, xk))
        got = act.coef(b, k)
        res["pairs"] += 1
        res["not zero"] += bool(got)
        want = move(act.sp, co[key], pi)
        res["off the pair"] += want is None
        res["differ"] += want is None or differ(want, got)
        if group != "C1" and got:
            res["sign: pairs"] += 1
            res["sign: differ"] += differ(move(act.sp, co[key], pi, False), got)
        alt = [x for x in others[key[:4]] if x != key]
        if got and alt:                         # control: another table of coincidences
            k2 = alt[0]
            if k2 not in co:
                co[k2] = sym.coef(*rep[k2][:2])
            _, _, zb, zk = rep[k2]
            p2 = {i: i for i in range(act.ni)}
            p2.update(zip(zb, xb))
            p2.update(zip(zk, xk))
            w2 = move(act.sp, co[k2], p2)
            res["other: pairs"] += 1
            res["other: differ"] += w2 is None or differ(w2, got)
    for x, v in res.items():
        tot[x] += v
    print(f"  {group} {'.'.join(inn)} + {'.'.join(ext)}*{n}, {nel} electrons, {Gam} 2S = {S2}: {len(ca)} CSFs "
          f"(symbolic {len(cs)}), {len(rep)} patterns; " + ", ".join(f"{x} {v}" for x, v in res.items())
          + f"; {time.time() - t0:.0f} s", flush=True)


def selection(G, allp):
    """the external patterns that cannot occur: two electrons from two shells into two other shells, no common irrep"""
    out = set()
    for b, k, t in allp:
        if t or sum(m for _, m in b) != 2 or sum(m for _, m in k) != 2:
            continue
        pb = set(G.products(b[0][0], b[-1][0]))
        pk = set(G.products(k[0][0], k[-1][0]))
        if not pb & pk:
            out.add((b, k, t))
    return out


def externals(group, inn, ext, sectors):
    t0 = time.time()
    sp = Sp(group, inn, ext, 4)
    allp, seen = count(ext), set()
    for nel, Gam, S2 in sectors:
        cs, done = sp.labels(nel, Gam, S2), set()
        for b in cs:
            for k in cs:
                key = pattern(sp, b, k)[0]
                if key in done:
                    continue
                done.add(key)
                o = outer(key)
                ok_ = o in allp
                if not ok_:
                    ok(f"pattern {o} is in the list", False)
                if o not in seen and sp.coef(b, k):
                    seen.add(o)
    rule = selection(sp.sp.G, allp)
    print(f"  {group} {'.'.join(inn)} + {'.'.join(ext)}*4: {len(seen)} of {len(allp)} external patterns occur, "
          f"{len(rule)} forbidden by the selection rule; {time.time() - t0:.0f} s", flush=True)
    return len(seen), len(allp), allp - seen == rule


def main():
    rng = random.Random(4)
    print("== (iii) the matrix from one coefficient per pattern")
    tot = collections.Counter()
    for case in (("C1", ["A", "A"], ["A"], 4, "A", 0, 6, 0), ("C1", ["A", "A"], ["A"], 4, "A", 2, 6, 0),
                 ("C1", ["A", "A"], ["A"], 3, "A", 1, 5, 0), ("C3v", ["A1", "E"], ["E"], 4, "A1", 0, 5, 1500)):
        expand(*case, rng, tot)
    ok(f"(iii) {tot['pairs']} pairs ({tot['not zero']} not zero), every one has a pattern ({tot['no pattern']} without), "
       f"{tot['differ']} differ, {tot['off the pair']} labels off the shells of the pair",
       tot["pairs"] > 20000 and tot["no pattern"] == 0 and tot["differ"] == 0)
    ok(f"control, the sign of the representative left out (C3v): {tot['sign: differ']} of {tot['sign: pairs']} pairs differ",
       tot["sign: differ"] > 20)
    ok(f"control, another table of coincidences: {tot['other: differ']} of {tot['other: pairs']} pairs differ",
       tot["other: differ"] > tot["other: pairs"] // 2)
    print("== (iv) the external overlap patterns")
    for group, inn, ext, secs, want in (
            ("C1", ["A", "A"], ["A"], [(4, "A", 0), (3, "A", 1)], 21),
            ("C3v", ["A1", "E"], ["A1", "E"], [(4, "A1", 0), (3, "E", 1), (4, "A2", 2)], 67),
            ("Cinfv", ["Sigma+", "Pi"], ["Sigma+", "Pi"], [(4, "Sigma+", 0), (3, "Pi", 1), (4, "Sigma-", 2)], 65)):
        n, m, rule = externals(group, inn, ext, secs)
        ok(f"(iv) {group}: {n} of {m} external patterns occur (want {want}); the missing ones are those of the selection rule",
           n == want and rule)
    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
