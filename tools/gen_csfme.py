"""Test numbers for a program that computes matrix elements between CSFs built from shells (format `leanfs-table/1`,
kind "csfme"): for small examples, the coefficient of every reduced integral in <Psi| H |Phi>, for every pair of
CSFs. tables/lf/csfme_<group>_<irreps of the shells>.json. Standard library only.

Read docs/SHELL_ENGINE.md first; the sections are cited. All indices count from 0.

  * "shells": the shells from the LOWEST (index 0) to the highest: {"gamma", "dim", "table"}, "table" the file with
    the states and the operators of this shell.
  * "sectors": one entry for each {"n", "Gamma", "2S"}: the number of electrons and the coupling of the whole chain.
  * "csfs": the CSFs of the sector (section 3), all of them, orthonormal. A CSF is a list with one entry per shell,
    from the lowest: [[n, v, 2S, Gamma, tau], Gamma_k, 2S_k]: the state of the shell k (the labels of "states" and of
    "bra", "ket" in shellops_*.json, with n in front) and the coupling of the shells 0 .. k. The new shell is on the
    left: Phi_k = (alpha_k Phi_(k-1))^(S_k Gamma_k). The last coupling is (Gamma, 2S) of the sector.
  * "pairs": {"bra": i, "ket": j, "h": [[a, d, value, value_ssq], ...],
              "X": [[a, b, c, d, kappa, value, value_ssq], ...], "H": number}, i and j indices into "csfs":
        <Psi_i| H |Phi_j> = sum value * h(a, d) + sum value * X^kappa(ab; cd),
    for the same component (g, M) on both sides (the number does not depend on it). h(a, d) and X^kappa(ab; cd) are
    the reduced integrals of section 5; a, b, c, d are indices of shells.
  * The integral labels are REPRESENTATIVES. The reduced integrals obey
        h(a, d) = h(d, a),  X^kappa(ab; cd) = X^kappa(cd; ab),  X^kappa(ba; cd) = s(ga, gb, kappa) X^kappa(ab; cd),
    s the exchange sign of the group table (section 1), so a coefficient has a meaning only after one label of each
    class is chosen. Here: h(a, d) with a >= d; X^kappa(ab; cd) with a >= b, c >= d and (a, b) >= (c, d)
    (lexicographic). A term with another label is brought to this form, with the factor s for each exchange inside a
    pair, and added up. The labels with a = b or c = d and s = -1 are left out: these integrals are zero.
  * Zeros. A label that is not listed in a pair has the coefficient zero. A pair that is not listed has no
    coefficient at all: <Psi_i| H |Phi_j> = 0 for all integrals. "npairs" is the number of all ordered pairs (i, j)
    of the sector (the square of the number of CSFs), so that a pair left out because it is zero can be told from a
    pair that is missing by mistake. Both (i, j) and (j, i) are listed.
  * "value" is the number in double precision, "value_ssq" the same number as a signed square: "-3/8" is -sqrt(3/8).
    That a sum over the chains is again one signed square is a fact of these examples, not a rule.
  * "integrals": one set of numerical values for all the representatives, {"h": [[a, d, number], ...],
    "X": [[a, b, c, d, kappa, number], ...]} (arbitrary decimals, not physical); "H" of a pair is the matrix element
    for this set. The list is also the list of all representatives of the example.
  * the determinant side: the component g = 0, M = S of the CSF, with the fermion order of section 1.

This script computes the numbers from the formulas (sections 4 to 6: the shell tables, the chains, the step factors;
the functions of checks/check_shell_ham.py). checks/check_csfme.py tests the files without them: it reads the files,
builds the CSFs on determinants, and compares every coefficient, the zeros included, with the matrix element of the
Hamiltonian in which the one integral is 1 and all the others are 0.
Usage: python tools/gen_csfme.py   (about twenty seconds)
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "checks"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402
import gen_shellops as GO  # noqa: E402
import check_shell_ham as H  # noqa: E402

EXAMPLES = [
    ("C1", ["A", "A", "A"], [(3, "A", 1), (3, "A", 3), (2, "A", 0), (4, "A", 0), (4, "A", 2)]),
    ("Cinfv", ["Sigma+", "Pi"], [(3, "Pi", 1), (4, "Sigma+", 0), (4, "Sigma-", 2), (4, "Delta", 0)]),
    ("Cinfv", ["Sigma+", "Pi", "Delta"], [(3, "Pi", 1), (4, "Sigma-", 2)]),
    ("Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi"],
     [(3, "Pi", 1), (4, "Sigma+", 0), (4, "Sigma-", 2), (4, "Delta", 0)]),
    ("C3v", ["E", "A1", "E"], [(3, "E", 1), (4, "A1", 0), (4, "A2", 2)]),
    ("O", ["T2", "E"], [(3, "T1", 1), (2, "A1", 0)]),
]


def file_name(group, gammas):
    return f"csfme_{group}_{'_'.join(GO.fname(x) for x in gammas)}.json"


def representative(sp, a, b, c, d, kap):
    """(label, sign) with X^kap(ab; cd) = sign * X(label), or (None, 0) if the integral is zero by symmetry."""
    g, sign = sp.gam, 1
    for x, y in ((a, b), (c, d)):
        if x == y and S.swap_sign(sp.G, g[x], g[y], kap) < 0:
            return None, 0
    if a < b:
        sign *= S.swap_sign(sp.G, g[a], g[b], kap)
        a, b = b, a
    if c < d:
        sign *= S.swap_sign(sp.G, g[c], g[d], kap)
        c, d = d, c
    if (a, b) < (c, d):
        a, b, c, d = c, d, a, b
    return (a, b, c, d, kap), sign


def labels(sp):
    """All ordered labels (a, d) and (a, b, c, d, kappa) of the Hamiltonian of section 5."""
    R = range(sp.N)
    one = [(a, d) for a in R for d in R if sp.gam[a] == sp.gam[d]]
    two = [(a, b, c, d, k) for a in R for b in R for c in R for d in R for k in sp.G.products(sp.gam[a], sp.gam[b])
           if k in sp.G.products(sp.gam[c], sp.gam[d])]
    return one, two


def exact(v):
    """The signed square; it must have a small denominator with the primes 2, 3, 5 only."""
    q = L.ssq(v)
    assert q is not None, v
    den = int(q.split("/")[1]) if "/" in q else 1
    for p in (2, 3, 5):
        while den % p == 0:
            den //= p
    assert den == 1, (v, q)
    return q


def build(group, gammas, sectors):
    sp = S.Space(S.load_group(group), gammas)
    one, two = labels(sp)
    terms = []                  # (representative, coefficient, chain)
    reps = set()
    for a, d in one:
        rep = (max(a, d), min(a, d))
        reps.add(rep)
        terms += [(rep, c, per) for c, per in H.hamiltonian_terms(sp, {(a, d): 1.0}, {})]
    for lab in two:
        rep, sign = representative(sp, *lab)
        if rep is None:
            continue
        reps.add(rep)
        terms += [(rep, sign * c, per) for c, per in H.hamiltonian_terms(sp, {}, {lab: 1.0})]
    rng = random.Random(20261211)
    num = {rep: round(rng.uniform(-1, 1), 3) for rep in sorted(reps, key=lambda r: (len(r), r))}
    secs = []
    for n, Gam, S2 in sectors:
        cs = [c for c, _ in H.csfs(sp, n, Gam, S2)]
        pairs = []
        for i, bra in enumerate(cs):
            for j, ket in enumerate(cs):
                acc = {}
                for rep, c, per in terms:
                    v = c * H.chain_reduced(sp, group, per, bra, ket)
                    if v:
                        acc[rep] = acc.get(rep, 0.0) + v
                acc = {r: exact(v) for r, v in acc.items() if abs(v) > 1e-11}
                if acc:
                    rows = [list(r) + [L.ssq_value(acc[r]), acc[r]] for r in sorted(acc)]
                    pairs.append({"bra": i, "ket": j, "h": [r for r in rows if len(r) == 4],
                                  "X": [r for r in rows if len(r) == 7],
                                  "H": round(sum(L.ssq_value(v) * num[r] for r, v in acc.items()), 13)})
        secs.append({"n": n, "Gamma": Gam, "2S": S2,
                     "csfs": [[[list(st.label), g, s2] for st, g, s2 in c] for c in cs],
                     "npairs": len(cs) ** 2, "pairs": pairs})
    return {"format": L.FORMAT, "kind": "csfme", "name": f"{group} {' '.join(gammas)} matrix elements",
            "description": f"the coefficient of every reduced integral in the matrix elements of the spin-free "
                           f"Hamiltonian between the CSFs of the shells {', '.join(gammas)} (lowest first) of {group}",
            "convention": __doc__.split("This script computes")[0].strip(),
            "generator": "tools/gen_csfme.py",
            "lean": ["OrbStep (orb_step)", "OrbChain (red_step)", "TensorRecouple (cprod_assoc, cprod_nine)",
                     "TensorSwap (cprod_swap)"],
            "contract": L.CONTRACT, "group": group, "table": f"{group}.json",
            "shells": [{"gamma": x, "dim": sp.d[k], "table": f"shellops_{group}_{GO.fname(x)}.json"}
                       for k, x in enumerate(gammas)],
            "integrals": {"h": [list(r) + [v] for r, v in num.items() if len(r) == 2],
                          "X": [list(r) + [v] for r, v in num.items() if len(r) == 5]},
            "sectors": secs}


def main():
    for group, gammas, sectors in EXAMPLES:
        t = build(group, gammas, sectors)
        path = os.path.join(ROOT, "tables", "lf", file_name(group, gammas))
        L.dump(t, path)
        ps = [p for s in t["sectors"] for p in s["pairs"]]
        print(f"{t['name']}: {sum(len(s['csfs']) for s in t['sectors'])} CSFs, "
              f"{sum(s['npairs'] for s in t['sectors'])} pairs, {len(ps)} of them not zero, "
              f"{sum(len(p['h']) + len(p['X']) for p in ps)} coefficients -> {os.path.relpath(path, ROOT)}", flush=True)
    assert H.FAIL == 0


if __name__ == "__main__":
    main()
