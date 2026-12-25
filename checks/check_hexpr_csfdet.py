#!/usr/bin/env python3
"""The phase between the CSFs of the C library hexpr and the CSFs of LeanFS, in Slater determinants.

  python3 check_hexpr_csfdet.py CSF_DUMP ME_DUMP

CSF_DUMP: output of checks/hexpr_c_csfdet.c, lines "norb steps ms_x2 alpha beta coef": hexpr's CSFs (hexpr_csf_to_dets)
  in determinants, all alpha operators in ascending orbital order, then all beta operators.
ME_DUMP: output of checks/hexpr_c_dump.c, lines "norb K p q brasteps ketsteps value" (hexpr_rank1_pair, hexpr_rank0_pair).

 1. The CSFs of Eq. (5) of the hexpr paper (the new orbital on the left, Condon-Shortley coefficients
    <1/2 m, S' M'|S M>, the orbital states 1, a+_m, a+_alpha a+_beta) are built here in determinants; these are the
    CSFs of LeanFS (check_hexpr_csf.py compares this construction with the Lean one). Checked for every CSF of 2, 3 and
    4 orbitals and every M:      |CSF>_C = eps |CSF>_Eq.(5),   eps = (-1)^(k(k-1)/2),  k = number of open shells.
    This is the phase that check_hexpr_c.py applies; here it is found from the determinants, not from the agreement of
    the matrix elements.
 2. The matrix elements that hexpr returns are those between its own CSFs of 1, with the operators applied to the
    determinants here: <bra|E_pq|ket> (hexpr_rank0_pair), and Edmonds' reduced element of (a+_p a~_q)^1
    (hexpr_rank1_pair, the convention of hexpr.h with the 3j symbol), for all pairs of CSFs and all p, q; a value that
    hexpr does not return counts as 0.
 Controls that must fail: 1 without eps; 2 with the CSFs of Eq. (5) in place of hexpr's.
Standard library only. Last line: FAILURES n; exit status 1 if n > 0.
"""
import sys
from collections import defaultdict
from math import factorial as fa, sqrt

TOL = 1e-12
A, B = 0, 1  # alpha, beta; a spin-orbital is (spin, orbital): sorted tuples are "all alpha, then all beta"


def cg(j1, m1, j2, m2, J, M):  # <j1 m1 j2 m2|J M>, doubled values, Racah's formula (Condon-Shortley)
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    if (j1 + j2 + J) % 2 or J > j1 + j2 or J < abs(j1 - j2): return 0.0
    pre = sqrt((J + 1) * fa((j1 + j2 - J)//2) * fa((j1 - j2 + J)//2) * fa((-j1 + j2 + J)//2) / fa((j1 + j2 + J)//2 + 1))
    pre *= sqrt(fa((j1+m1)//2) * fa((j1-m1)//2) * fa((j2+m2)//2) * fa((j2-m2)//2) * fa((J+M)//2) * fa((J-M)//2))
    s = 0.0
    for z in range(0, j1 + j2 + J + 1):
        d = [z, (j1 + j2 - J)//2 - z, (j1 - m1)//2 - z, (j2 + m2)//2 - z, (J - j2 + m1)//2 + z, (J - j1 - m2)//2 + z]
        if min(d) < 0: continue
        den = 1
        for x in d: den *= fa(x)
        s += (-1) ** z / den
    return pre * s


def threej(j1, m1, j2, m2, j3, m3):  # doubled values
    if m1 + m2 + m3 != 0: return 0.0
    return (-1) ** ((j1 - j2 - m3) // 2) / sqrt(j3 + 1) * cg(j1, m1, j2, m2, j3, -m3)


def create(so, vec):  # a+_so on {sorted tuple of spin-orbitals: coefficient}
    out = {}
    for d, c in vec.items():
        if so in d: continue
        pos = sum(1 for x in d if x < so)
        key = tuple(sorted(d + (so,)))
        out[key] = out.get(key, 0.0) + (-1) ** pos * c
    return out


def annih(so, vec):
    out = {}
    for d, c in vec.items():
        if so not in d: continue
        pos = d.index(so)
        key = d[:pos] + d[pos + 1:]
        out[key] = out.get(key, 0.0) + (-1) ** pos * c
    return out


def add(a, b, c=1.0):
    for k, v in b.items(): a[k] = a.get(k, 0.0) + c * v
    return a


def dot(a, b): return sum(v * b.get(k, 0.0) for k, v in a.items())


def eq5(steps):
    """The CSF of Eq. (5) for a step vector: {M: vector}, and its doubled spin."""
    st, S = {0: {(): 1.0}}, 0
    for k, c in enumerate(steps):
        if c == "0": continue
        if c == "3":  # a+_alpha a+_beta on the left
            st = {M: create((A, k), create((B, k), v)) for M, v in st.items()}
            continue
        S2 = S + 1 if c == "1" else S - 1
        new = {}
        for M in range(-S2, S2 + 1, 2):
            v = {}
            for m, sp in ((1, A), (-1, B)):
                if (M - m) in st:
                    w = cg(1, m, S, M - m, S2, M)
                    if w: add(v, create((sp, k), st[M - m]), w)
            new[M] = v
        st, S = new, S2
    return st, S


def eps(steps):
    k = sum(1 for c in steps if c in "12")
    return -1.0 if (k * (k - 1) // 2) % 2 else 1.0


def e_pq(p, q, vec):
    out = {}
    for sp in (A, B): add(out, create((sp, p), annih((sp, q), vec)))
    return out


def t1(p, q, mu, vec):  # (a+_p a~_q)^1_mu, a~_{+1/2} = a_beta, a~_{-1/2} = -a_alpha
    out = {}
    for m1, s1 in ((1, A), (-1, B)):
        m2 = mu - m1
        if abs(m2) != 1: continue
        w = cg(1, m1, 1, m2, 2, mu)
        if not w: continue
        x = annih((B, q), vec) if m2 == 1 else {k: -v for k, v in annih((A, q), vec).items()}
        add(out, create((s1, p), x), w)
    return out


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    csf = defaultdict(lambda: defaultdict(dict))  # (norb, steps) -> M -> vector
    for line in open(sys.argv[1]):
        t = line.split()
        if len(t) != 6: continue
        norb, steps, ms, al, be, co = int(t[0]), t[1], int(t[2]), int(t[3]), int(t[4]), float(t[5])
        det = tuple(sorted([(A, p) for p in range(norb) if al >> p & 1] + [(B, p) for p in range(norb) if be >> p & 1]))
        csf[(norb, steps)][ms][det] = co
    me = {}
    for line in open(sys.argv[2]):
        t = line.split()
        if len(t) != 7: continue
        me[(int(t[0]), int(t[1]), int(t[2]), int(t[3]), t[4], t[5])] = float(t[6])
    fails = 0

    # 1. the phase
    n1 = bad1 = bad1c = 0
    worst = 0.0
    ref = {}
    for (norb, steps), byM in sorted(csf.items()):
        st, S = eq5(steps)
        ref[(norb, steps)] = st
        if sorted(byM) != sorted(st):
            bad1 += 1
            continue
        for M in st:
            n1 += 1
            keys = set(st[M]) | set(byM[M])
            d = max([abs(byM[M].get(k, 0.0) - eps(steps) * st[M].get(k, 0.0)) for k in keys] + [0.0])
            dc = max([abs(byM[M].get(k, 0.0) - st[M].get(k, 0.0)) for k in keys] + [0.0])
            worst = max(worst, d)
            bad1 += d > TOL
            bad1c += dc > TOL
    print(f"1. |CSF>_C = eps |CSF>_Eq.(5): {len(csf)} CSFs, {n1} (CSF, M), largest difference {worst:.3e}:"
          f" {'ok' if bad1 == 0 and n1 > 0 else 'FAIL'}")
    fails += (bad1 != 0 or n1 == 0)
    print(f"   control, without eps: {bad1c} (CSF, M) differ: {'ok' if bad1c > 0 else 'FAIL (control passed)'}")
    fails += (bad1c == 0)

    # 2. hexpr's matrix elements between its own CSFs
    def run(table):
        cnt = bad = seen = 0
        wst = 0.0
        byn = defaultdict(list)
        for (norb, steps) in table: byn[norb].append(steps)
        for norb, lst in sorted(byn.items()):
            spin = {s: max(table[(norb, s)]) for s in lst}
            nel = {s: sum((c in "12") + 2 * (c == "3") for c in s) for s in lst}
            for ket in lst:
                Sk = spin[ket]
                for p in range(norb):
                    for q in range(norb):
                        e = e_pq(p, q, table[(norb, ket)][Sk])
                        tt = {mu: {M: t1(p, q, mu, table[(norb, ket)][M]) for M in table[(norb, ket)]}
                              for mu in (-2, 0, 2)}
                        for bra in lst:
                            if nel[bra] != nel[ket]: continue
                            Sb = spin[bra]
                            # rank 0
                            want = me.get((norb, 0, p, q, bra, ket), 0.0)
                            got = dot(table[(norb, bra)][Sk], e) if Sb == Sk else 0.0
                            cnt += 1; seen += (norb, 0, p, q, bra, ket) in me
                            wst = max(wst, abs(got - want)); bad += abs(got - want) > TOL
                            # rank 1: R from every nonzero 3j, all must agree
                            want = me.get((norb, 1, p, q, bra, ket), 0.0)
                            if abs(Sb - Sk) > 2 or Sb + Sk < 2:
                                cnt += 1; bad += abs(want) > TOL
                                continue
                            for Mb in range(-Sb, Sb + 1, 2):
                                for mu in (-2, 0, 2):
                                    Mk = Mb - mu
                                    if abs(Mk) > Sk: continue
                                    w = (-1) ** ((Sb - Mb) // 2) * threej(Sb, -Mb, 2, mu, Sk, Mk)
                                    val = dot(table[(norb, bra)][Mb], tt[mu][Mk])
                                    cnt += 1
                                    wst = max(wst, abs(val - w * want)); bad += abs(val - w * want) > TOL
                            seen += (norb, 1, p, q, bra, ket) in me
        return cnt, bad, seen, wst

    cnt, bad, seen, wst = run(csf)
    ok2 = bad == 0 and seen == len(me) and seen > 0
    print(f"2. hexpr's elements between its CSFs in determinants: {cnt} comparisons, {seen} of {len(me)} entries of"
          f" hexpr used, largest difference {wst:.3e}: {'ok' if ok2 else 'FAIL'}")
    fails += not ok2
    cnt, badc, _, _ = run(ref)
    print(f"   control, with the CSFs of Eq. (5): {badc} differ: {'ok' if badc > 0 else 'FAIL (control passed)'}")
    fails += (badc == 0)
    print(f"FAILURES {fails}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
