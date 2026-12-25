"""The first-order interacting space of a reference (docs/SHELL_ENGINE.md, section 18; hexpr's request R22, item 3,
from R13, item 4). Standard library only.

H = sum_I x_I O_I, the sum over the representatives I of the reduced integrals h(a, d), X^kappa(ab; cd) (section 13),
O_I the operator that multiplies x_I. For reference CSFs Phi_1 ... Phi_r and a sector (n, Gamma, S) of target CSFs:

  * the coefficient vector of a target Psi: c_(i, I)(Psi) = <Psi| O_I |Phi_i> (sections 4 to 6; the numbers of
    tables/lf/csfme_*.json are of this kind);
  * Psi INTERACTS with the references if this vector is not zero: for some values of the integrals <Psi|H|Phi_i> != 0;
  * the first-order interacting space of a reference function Psi_0 = sum_i w_i Phi_i is the span of the vectors
    Q O_I Psi_0 over all I (Q removes the references); the part of it with the occupations nu of the shells has the
    dimension = the rank of the matrix [Psi, I] -> sum_i w_i c_(i, I)(Psi), Psi over the targets with the occupations
    nu that are not references;
  * the space of the whole reference space (the span over i and I) has the dimension = the rank of [Psi, (i, I)].
  * `may_interact(bra, ket)`: a test on the labels alone (the occupations, shell states, couplings); False means that
    <bra|H|ket> = 0 for all integrals. Never wrong; it does not find all zeros.

Usage as a library: Fois(group, gammas) and its methods; as a script it prints the examples of section 18:
    python tools/lffois.py
"""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "checks"))
import lfshell as S  # noqa: E402
import gen_csfme as GC  # noqa: E402
import check_shell_ham as H  # noqa: E402

TOL = 1e-9


def rank(rows, tol=TOL):
    """The rank of a list of rows {column: value} (Gaussian elimination with the largest pivot)."""
    rows = [dict(r) for r in rows if r]
    rk = 0
    while rows:
        best = None
        for i, r in enumerate(rows):
            for c, v in r.items():
                if best is None or abs(v) > best[0]:
                    best = (abs(v), i, c)
        if best is None or best[0] < tol:
            break
        _, i, c = best
        piv = rows.pop(i)
        rk += 1
        new = []
        for r in rows:
            f = r.get(c, 0.0) / piv[c]
            if f:
                r = {k: r.get(k, 0.0) - f * piv.get(k, 0.0) for k in set(r) | set(piv)}
            r = {k: v for k, v in r.items() if abs(v) > tol * 1e-3}
            if r:
                new.append(r)
        rows = new
    return rk


def occupation(csf):
    return tuple(st.n for st, _, _ in csf)


class Fois:
    """The shells of one example: the terms of H for every representative, the CSFs, the coefficients."""

    def __init__(self, group, gammas):
        self.group, self.gammas = group, list(gammas)
        self.sp = S.Space(S.load_group(group), gammas)
        self._terms = None
        self._ops = {}

    # ------------------------------------------------------------ the formulas (sections 4 to 6)
    def terms(self):
        """[(representative, coefficient, chain)]: H = sum_I x_I sum_(chains of I) coefficient * chain."""
        if self._terms is None:
            sp = self.sp
            one, two = GC.labels(sp)
            out = []
            for a, d in one:
                rep = (max(a, d), min(a, d))
                out += [(rep, c, per) for c, per in H.hamiltonian_terms(sp, {(a, d): 1.0}, {})]
            for lab in two:
                rep, sign = GC.representative(sp, *lab)
                if rep is not None:
                    out += [(rep, sign * c, per) for c, per in H.hamiltonian_terms(sp, {}, {lab: 1.0})]
            self._terms = out
        return self._terms

    def coefficients(self, bra, ket):
        """{representative: <bra| O_I |ket>} without the zeros (chains of labels as in check_shell_ham.csfs)."""
        acc = {}
        for rep, c, per in self.terms():
            # a chain can act only if it moves the right numbers of electrons: cheap filter on the shells it touches
            v = H.chain_reduced(self.sp, self.group, per, bra, ket)
            if v:
                acc[rep] = acc.get(rep, 0.0) + c * v
        return {r: v for r, v in acc.items() if abs(v) > TOL}

    def csfs(self, n, Gam, S2, build=False):
        """The CSFs of a sector, lowest shell first: [(shell state, Gamma_k, 2S_k)]; with build=True also the multiplet
        on determinants."""
        cs = H.csfs(self.sp, n, Gam, S2)
        return cs if build else [c for c, _ in cs]

    # ------------------------------------------------------------ the space
    def analyse(self, refs, n, Gam, S2, weights=None):
        """refs: CSFs (from csfs) of the sector (n, Gam, S2). Returns a dict:
        "targets": [(csf, {(i, rep): value})] for all CSFs of the sector that are not references;
        "interacting": the indices of the targets with a nonzero vector;
        "by_occ": {occupations: (number of targets, interacting, rank for Psi_0, rank for the space)};
        Psi_0 = sum_i weights[i] Phi_i (default: weights 1 / sqrt(r), any generic choice)."""
        allc = self.csfs(n, Gam, S2)
        keys = [self.key(c) for c in allc]
        rkeys = [self.key(c) for c in refs]
        targets = []
        for c, k in zip(allc, keys):
            if k in rkeys:
                continue
            vec = {}
            for i, r in enumerate(refs):
                for rep, v in self.coefficients(c, r).items():
                    vec[(i, rep)] = v
            targets.append((c, vec))
        if weights is None:
            weights = [1.0 / math.sqrt(len(refs))] * len(refs)
        by_occ = {}
        for c, vec in targets:
            by_occ.setdefault(occupation(c), []).append(vec)
        summary = {}
        for occ, vecs in sorted(by_occ.items()):
            psi0 = []
            for vec in vecs:
                row = {}
                for (i, rep), v in vec.items():
                    row[rep] = row.get(rep, 0.0) + weights[i] * v
                psi0.append(row)
            summary[occ] = (len(vecs), sum(1 for v in vecs if v), rank(psi0), rank(vecs))
        return {"targets": targets, "interacting": [j for j, (_, v) in enumerate(targets) if v], "by_occ": summary}

    @staticmethod
    def basis(targets, occ, weights):
        """An orthonormal basis of the first-order interacting space of Psi_0 = sum_i weights[i] Phi_i with the
        occupations occ: a list of {index into targets: coefficient}. The vectors w_I = sum_Psi c_I(Psi) Psi, by
        Gram-Schmidt in the order of the representatives."""
        idx = [j for j, (c, _) in enumerate(targets) if occupation(c) == occ]
        cols = {}
        for j in idx:
            for (i, rep), v in targets[j][1].items():
                cols.setdefault(rep, {})
                cols[rep][j] = cols[rep].get(j, 0.0) + weights[i] * v
        out = []
        for rep in sorted(cols, key=lambda r: (len(r), r)):
            w = dict(cols[rep])
            for b in out:
                f = sum(v * b.get(j, 0.0) for j, v in w.items())
                for j, v in b.items():
                    w[j] = w.get(j, 0.0) - f * v
            nrm = math.sqrt(sum(v * v for v in w.values()))
            if nrm > 1e-7:
                out.append({j: v / nrm for j, v in w.items() if abs(v) > 1e-14})
        return out

    @staticmethod
    def key(csf):
        return tuple((st.label, g, s2) for st, g, s2 in csf)

    # ------------------------------------------------------------ the test on labels
    def _shell_ok(self, k, g, f, ncr, nan):
        """Is there an operator of the shell k with ncr creation and nan annihilation operators (in the normal order of
        section 6) with a listed element between the states g and f?"""
        if ncr == nan == 0:
            return g.label == f.label
        name = "C" * ncr + "A" * nan
        key = (k, name, g.label, f.label)
        if key not in self._ops:
            tab = H.shell_table(self.group, self.sp.gam[k])
            self._ops[key] = any(x[0] == name and x[4] == g.label and x[5] == f.label for x in tab)
        return self._ops[key]

    def _irreps_of(self, counts):
        """All irreps in the product of gamma_j^(m_j) over the given (shell, m_j)."""
        G = self.sp.G
        cur = {G.unit}
        for j, m in counts:
            for _ in range(m):
                cur = {z for x in cur for z in G.products(x, self.sp.gam[j])}
        return cur

    def may_interact(self, bra, ket, _cut=0):
        """False only if <bra|H|ket> = 0 for all integrals, by these conditions on the labels (section 18, item 3):
        there are numbers m_j of elementary operators on the shells j (sum 2 or 4, m_j >= |dn_j|, m_j = dn_j mod 2)
        such that every shell has an operator with (m_j + dn_j)/2 creation and (m_j - dn_j)/2 annihilation operators
        with a listed element (m_j = 0: equal states), and at every level k the couplings (Gamma_k, S_k) of bra and ket
        are joined by a rank theta_k = (kappa, k) with
            k <= min(p_k, P - p_k)/2, 2k = p_k mod 2, kappa in (prod_(j<=k) gamma_j^m_j) and in (prod_(j>k) gamma_j^m_j),
        p_k = sum_(j<=k) m_j the number of operators on the shells up to k, P = sum m_j."""
        sp, G = self.sp, self.sp.G
        N = len(bra)
        if (bra[-1][1], bra[-1][2]) != (ket[-1][1], ket[-1][2]):
            return False
        dn = [bra[k][0].n - ket[k][0].n for k in range(N)]
        if sum(dn) != 0 or any(abs(x) > 2 for x in dn) or sum(abs(x) for x in dn) > 4:
            return False
        opts = []
        for k in range(N):
            o = [m for m in range(5) if m >= abs(dn[k]) and (m - dn[k]) % 2 == 0
                 and self._shell_ok(k, bra[k][0], ket[k][0], (m + dn[k]) // 2, (m - dn[k]) // 2)]
            if not o:
                return False
            opts.append(o)
        for ms in itertools.product(*opts):
            P = sum(ms)
            if P not in (2, 4):
                continue
            ok = True
            p = 0
            for k in range(N - 1):
                p += ms[k]
                Sb, Sk = bra[k][2], ket[k][2]
                kmax2 = min(p, P - p) - 2 * _cut      # _cut = 1 only for a control of check_fois
                if not any(abs(Sb - Sk) <= k2 <= Sb + Sk and (Sb + Sk + k2) % 2 == 0
                           for k2 in range(p % 2, kmax2 + 1, 2)):
                    ok = False
                    break
                low = self._irreps_of([(j, ms[j]) for j in range(k + 1)])
                high = self._irreps_of([(j, ms[j]) for j in range(k + 1, N)])
                if not any(bra[k][1] in G.products(kap, ket[k][1]) for kap in low & high):
                    ok = False
                    break
            if ok:
                return True
        return False


# ---------------------------------------------------------------- the examples of section 18
def find(fo, n, Gam, S2, want):
    """The CSF of the sector whose shell states (n, v, 2S, Gamma, tau) and couplings are `want`:
    [(state label, Gamma_k, 2S_k)] lowest first."""
    for c in fo.csfs(n, Gam, S2):
        if [(st.label, g, s2) for st, g, s2 in c] == [(tuple(a), b, d) for a, b, d in want]:
            return c
    raise KeyError(want)


EXAMPLES = [
    # name, group, shells (lowest first; the internal ones first), sector, references (labels of the chains)
    ("C1, three open shells, doublet, both couplings as references; two external orbitals", "C1", ["A"] * 5, (3, "A", 1),
     [[((1, 1, 1, "A", 0), "A", 1), ((1, 1, 1, "A", 0), "A", 0), ((1, 1, 1, "A", 0), "A", 1)] +
      [((0, 0, 0, "A", 0), "A", 1)] * 2,
      [((1, 1, 1, "A", 0), "A", 1), ((1, 1, 1, "A", 0), "A", 2), ((1, 1, 1, "A", 0), "A", 1)] +
      [((0, 0, 0, "A", 0), "A", 1)] * 2]),
    ("C1, two closed shells and one open shell, doublet; two external orbitals", "C1", ["A"] * 5, (5, "A", 1),
     [[((2, 0, 0, "A", 0), "A", 0), ((2, 0, 0, "A", 0), "A", 0), ((1, 1, 1, "A", 0), "A", 1)] +
      [((0, 0, 0, "A", 0), "A", 1)] * 2]),
    ("C1, closed shell; two external orbitals", "C1", ["A"] * 4, (4, "A", 0),
     [[((2, 0, 0, "A", 0), "A", 0), ((2, 0, 0, "A", 0), "A", 0)] + [((0, 0, 0, "A", 0), "A", 0)] * 2]),
    ("Cinfv, sigma^2 pi^2 3Sigma-; external sigma and pi", "Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi"], (4, "Sigma-", 2),
     [[((2, 0, 0, "Sigma+", 0), "Sigma+", 0), ((2, 2, 2, "Sigma-", 0), "Sigma-", 2)] +
      [((0, 0, 0, "Sigma+", 0), "Sigma-", 2)] * 2]),
    ("C3v, e^2 3A2 with a1 closed; external e", "C3v", ["A1", "E", "E"], (4, "A2", 2),
     [[((2, 0, 0, "A1", 0), "A1", 0), ((2, 2, 2, "A2", 0), "A2", 2), ((0, 0, 0, "A1", 0), "A2", 2)]]),
]


def main():
    for name, group, gammas, (n, Gam, S2), refs in EXAMPLES:
        fo = Fois(group, gammas)
        R = [find(fo, n, Gam, S2, r) for r in refs]
        res = fo.analyse(R, n, Gam, S2)
        tg = res["targets"]
        lab = sum(1 for c, _ in tg if any(fo.may_interact(c, r) for r in R))
        print(f"{name}: {len(tg)} CSFs besides the reference, {len(res['interacting'])} interact, "
              f"the label test keeps {lab}; dimension of the space {sum(x[2] for x in res['by_occ'].values())}"
              + (f" (of the whole reference space {sum(x[3] for x in res['by_occ'].values())})" if len(R) > 1 else ""))
        for occ, (nt, ni, r0, rr) in res["by_occ"].items():
            print(f"    occupations {occ}: {nt} CSFs, {ni} interact, dimension {r0}")


if __name__ == "__main__":
    main()
