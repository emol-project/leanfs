#!/usr/bin/env python3
"""Symbolic orbitals: the coefficients of a matrix element under a renaming of the shells (hexpr R32;
docs/SHELL_ENGINE.md section 8; Lean SymChain.coef_rename; notes/PLAN_symbolic_20261217_ja.md, section 6, checks
(i), (ii), (v)). Standard library only.

A renaming pi maps the shells of a small space (the symbolic shells) injectively into the shells of a space, keeping
the irreps. A CSF is renamed by putting its shell states on the shells pi(k), empty states elsewhere, and copying the
couplings of its open shells in their order. The claim (Lean: coef_rename_sorted): if pi keeps the order of the open
shells of the bra and, separately, of the ket, then

  (i)  for H (section 5): coefficient(representative(pi I)) = sign(pi I) * coefficient(I) for every label I, the sign
       from the exchange of a, b or c, d (section 5, tools/gen_csfme.representative), and nothing else;
  (v)  for operators with a rank (section 19): the reduced element of the product of operators at the shells
       (a, d) or (a, c, d, b), coupled to (kappa, k), equals the one at the renamed shells, for every rank.

The pairs and the renamings are random (fixed seeds); every renaming is classified by the open shells of the pair:
'global' (the order of all open shells kept), 'separate' (kept for bra and ket separately only) or 'broken'.
Controls (ii): a broken order must give differences, and the sign of (i) left out must give differences wherever it
is -1 (it is +1 in C1, so C3v, O and C-inf-v are needed).
Usage: python3 checks/check_symbolic.py
"""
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
import lfrank as RK  # noqa: E402
import check_rank_ops as CR  # noqa: E402

TOL = 1e-9
FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


class Rename:
    """CSFs of the symbolic shells `sym` and of the shells `act`, the renamings of one into the other."""

    def __init__(self, sp, sa, cs, ca):
        self.sp, self.sa, self.A1, self.cs, self.ca = sp, sa, sp.G.unit, cs, ca
        self.look = {self.key(c): c for c in ca}
        self.empty = {k: st.label for c in ca for k, (st, _, _) in enumerate(c) if st.n == 0}
        sym, act = sp.gam, sa.gam
        self.maps = [p for p in itertools.permutations(range(sa.N), sp.N)
                     if all(act[p[k]] == sym[k] for k in range(sp.N)) and p != tuple(range(sp.N))]

    @staticmethod
    def key(c):
        return tuple((st.label, g, s) for st, g, s in c)

    def opens(self, c):
        return [k for k in range(self.sp.N) if 0 < c[k][0].n < 2 * self.sp.d[k]]

    def ren(self, c, pi):
        """The renamed CSF (None if it is not a CSF of the space): the couplings of the open shells by position."""
        N = self.sa.N
        lab = [self.empty.get(k) for k in range(N)]
        for k in range(self.sp.N):
            lab[pi[k]] = c[k][0].label
        op = self.opens(c)
        cpl = {pi[y]: (c[x][1], c[x][2]) for x, y in zip(op, sorted(op, key=lambda k: pi[k]))}
        cur, out = (self.A1, 0), []
        for k in range(N):
            cur = cpl.get(k, cur)
            out.append((lab[k],) + cur)
        return self.look.get(tuple(out))

    def kind(self, pi, bra, ket):
        mono = lambda o: all(pi[x] < pi[y] for x, y in zip(o, o[1:]))
        ob, ok_ = self.opens(bra), self.opens(ket)
        if mono(sorted(set(ob) | set(ok_))):
            return "global"
        return "separate" if mono(ob) and mono(ok_) else "broken"


def diff(a, b):
    return max([abs(a.get(r, 0.0) - b.get(r, 0.0)) for r in set(a) | set(b)] + [0.0])


# ---------------------------------------------------------------- (i), (ii): the Hamiltonian
def ren_label(sa, r, pi):
    """The representative of the renamed label and the sign: X(pi I) = sign X(rep)."""
    if len(r) == 2:
        a, d = pi[r[0]], pi[r[1]]
        return (max(a, d), min(a, d)), 1
    return GC.representative(sa, pi[r[0]], pi[r[1]], pi[r[2]], pi[r[3]], r[4])


def check_h(group, sym, act, n, Gam, S2, npairs, rng, tot):
    t0 = time.time()
    fs, fa = F.Fois(group, sym), F.Fois(group, act)
    cs, ca = fs.csfs(n, Gam, S2), fa.csfs(n, Gam, S2)
    R = Rename(fs.sp, fa.sp, cs, ca)
    res = {k: [0, 0, 0.0] for k in ("global", "separate", "broken", "nosign")}
    nz = 0
    for _ in range(npairs):
        bra, ket, pi = rng.choice(cs), rng.choice(cs), rng.choice(R.maps)
        b2, k2 = R.ren(bra, pi), R.ren(ket, pi)
        if b2 is None or k2 is None:
            continue
        A, B = fs.coefficients(bra, ket), fa.coefficients(b2, k2)
        want, raw, neg = {}, {}, False
        for r, v in A.items():
            r2, s = ren_label(fa.sp, r, pi)
            want[r2] = want.get(r2, 0.0) + s * v
            raw[r2] = raw.get(r2, 0.0) + v
            neg |= s < 0
        kind = R.kind(pi, bra, ket)
        d = diff(want, B)
        nz += bool(A)
        for k in [kind] + (["nosign"] if neg and kind != "broken" else []):
            dk = diff(raw, B) if k == "nosign" else d
            res[k][0] += 1
            res[k][1] += dk > TOL
            res[k][2] = max(res[k][2], dk)
    for k, v in res.items():
        for j in range(3):
            tot[k][j] = tot[k][j] + v[j] if j < 2 else max(tot[k][j], v[j])
    print(f"  {group} {','.join(sym)} -> {','.join(act)}, n = {n}: {len(cs)} and {len(ca)} CSFs, {nz} pairs not zero; "
          + ", ".join(f"{k} {v[0]} ({v[1]} differ)" for k, v in res.items()) + f"; {time.time() - t0:.0f} s", flush=True)
    return res


# ---------------------------------------------------------------- (v): operators with a rank
def check_rank(group, gammas, nel, trials, rng, tot):
    t0 = time.time()
    sp = S.Space(S.load_group(group), gammas)
    G, N = sp.G, sp.N
    cs = CR.built_csfs(sp, nel)
    plain = [c for c, _ in cs]
    R = Rename(sp, sp, plain, plain)
    res = {k: [0, 0, 0.0] for k in ("global", "separate", "broken")}

    def red(lab, src_g, src_s, bra, ket):
        kinds = "ca" if len(lab) == 2 else "ccaa"
        ops = [S.create_op(sp, x) if t == "c" else S.ann_op(sp, x) for x, t in zip(lab, kinds)]
        return RK.chain_rank_reduced(sp, group, RK.rank_chains(sp, ops, list(lab), kinds, src_g, src_s), bra, ket)

    for _ in range(trials):
        pi = rng.choice(R.maps)
        if rng.random() < .4:
            a, d = rng.randrange(N), rng.randrange(N)
            kap, k2 = rng.choice(G.products(sp.gam[a], sp.gam[d])), rng.choice((0, 2))
            lab, sg, ss, up, dn = (a, d), (0, 1, kap), (0, 1, k2), [a], [d]
        else:
            a, b, c, d = (rng.randrange(N) for _ in range(4))
            k1, k3 = rng.choice(G.products(sp.gam[a], sp.gam[b])), rng.choice(G.products(sp.gam[c], sp.gam[d]))
            kap = rng.choice(G.products(k1, k3))
            s1, s2 = rng.choice((0, 2)), rng.choice((0, 2))
            k2 = rng.choice(S.SPIN.products(s1, s2))
            lab, sg, ss, up, dn = (a, c, d, b), ((0, 3, k1), (1, 2, k3), kap), ((0, 3, s1), (1, 2, s2), k2), [a, c], [b, d]
        if kap == G.unit and k2 == 0:
            continue
        pairs = CR.fitting_pairs(sp, cs, [up.count(k) - dn.count(k) for k in range(N)], kap, k2)
        for (bra, _), (ket, _) in rng.sample(pairs, min(6, len(pairs))):
            v = red(lab, sg, ss, bra, ket)
            if abs(v) < TOL:
                continue
            b2, kt2 = R.ren(bra, pi), R.ren(ket, pi)
            if b2 is None or kt2 is None:
                continue
            w = red(tuple(pi[x] for x in lab), sg, ss, b2, kt2)
            kind = R.kind(pi, bra, ket)
            res[kind][0] += 1
            res[kind][1] += abs(v - w) > TOL
            res[kind][2] = max(res[kind][2], abs(v - w))
    for k, v in res.items():
        for j in range(3):
            tot[k][j] = tot[k][j] + v[j] if j < 2 else max(tot[k][j], v[j])
    print(f"  {group} {','.join(gammas)}, n = {nel}: {len(cs)} CSFs; "
          + ", ".join(f"{k} {v[0]} ({v[1]} differ)" for k, v in res.items()) + f"; {time.time() - t0:.0f} s", flush=True)


def main():
    rng = random.Random(32)
    print("== (i), (ii) the Hamiltonian: coefficients of every label under renamings (and injections)")
    tot = {k: [0, 0, 0.0] for k in ("global", "separate", "broken", "nosign")}
    for case in (("C1", ["A"] * 4, ["A"] * 4, 4, "A", 0, 1500),
                 ("C1", ["A"] * 3, ["A"] * 5, 3, "A", 1, 800),
                 ("C3v", ["E"] * 3, ["E"] * 3, 3, "E", 1, 1500),
                 ("C3v", ["A1", "E", "A1", "E"], ["A1", "E", "A1", "E"], 4, "E", 0, 1000),
                 ("C3v", ["E", "A1", "E"], ["A1", "E", "E", "A1", "E"], 3, "A2", 1, 600),
                 ("O", ["E", "T2", "E"], ["E", "T2", "E"], 3, "T1", 1, 600),
                 ("Cinfv", ["Pi"] * 3, ["Pi"] * 3, 3, "Pi", 1, 1000)):
        check_h(*case[:6], case[6], rng, tot)
    g, s, b, ns = tot["global"], tot["separate"], tot["broken"], tot["nosign"]
    ok(f"(i) order of all open shells kept: {g[0]} pairs, none differs (largest {g[2]:.1e})", g[0] > 500 and g[1] == 0)
    ok(f"(i) order kept for bra and ket separately only: {s[0]} pairs, none differs (largest {s[2]:.1e})",
       s[0] > 100 and s[1] == 0)
    ok(f"(ii) control, order broken: {b[1]} of {b[0]} pairs differ", b[0] > 100 and b[1] > b[0] // 4)
    ok(f"(ii) control, sign left out: {ns[1]} of {ns[0]} pairs with a sign -1 differ", ns[0] > 20 and ns[1] == ns[0])

    print("== (v) operators with a rank: reduced elements under renamings")
    tot = {k: [0, 0, 0.0] for k in ("global", "separate", "broken")}
    for case in (("C1", ["A"] * 4, 3, 400), ("C3v", ["E"] * 3, 3, 500), ("C3v", ["A1", "E", "A1", "E"], 3, 400),
                 ("Cinfv", ["Pi"] * 3, 3, 400)):
        check_rank(*case, rng, tot)
    g, s, b = tot["global"], tot["separate"], tot["broken"]
    ok(f"(v) order of all open shells kept: {g[0]} elements, none differs (largest {g[2]:.1e})", g[0] > 200 and g[1] == 0)
    ok(f"(v) order kept separately only: {s[0]} elements, none differs (largest {s[2]:.1e})", s[0] > 60 and s[1] == 0)
    ok(f"(v) control, order broken: {b[1]} of {b[0]} elements differ", b[0] > 100 and b[1] > b[0] // 4)

    if FAIL:
        print(f"{len(FAIL)} FAILED")
        sys.exit(1)
    print("all passed")


if __name__ == "__main__":
    main()
