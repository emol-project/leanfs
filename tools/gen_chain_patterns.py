"""The table of cases for rearranging the Hamiltonian into chains over the shells (format `leanfs-table/1`,
kind "chains"): tables/lf/chain_patterns.json. Standard library only.

The two-electron operator Z^kappa(a, c, d, b) = a+_a a+_c a~_d a~_b coupled as
((a+_a a~_b)^(kappa 0) (a+_c a~_d)^(kappa 0))^(A1 0) (positions 0, 1, 2, 3 in the written order; the coupling pairs
0 with 3 and 1 with 2) and the one-electron operator (a+_a a~_d)^(A1 0) (positions 0, 1) are sums of chains

    eps * (space recoupling) * (spin recoupling) * (h_top (h_next ( .. h_lowest))),

one case for every way the shells a, b, c, d can coincide and be ordered (75 ordered partitions of four operators,
3 of two). A case gives
  "pattern": the ranks of the shells of (a, b, c, d) (0 = the lowest shell; equal ranks = the same shell),
  "order":   the positions sorted by shell, highest first, stable,
  "eps":     the sign of that permutation of the four (two) fermion operators,
  "groups":  [[rank, kinds ("C", "CA", "CCA", ...), [positions]] from the top; the operators of one shell are coupled
             as in tables/lf/shellops_*.json: (x y), ((C C) A), (C (A A)), ((C C) (A A)),
  "shape":   the tree (h_top (h_next (.. h_lowest))) over the positions,
  "spin":    [{"tree": the shape with the doubled spin of every node, as [left, right, 2k], "value", "value_ssq"}]:
             the spin recoupling numbers (the overlap of the tree with the source tree, Condon-Shortley couplings);
             these do not depend on the group.
The space recoupling is the same overlap with the couplings of the group table (`lfshell.tree_overlap` on the same
shape with the irreps as labels); it depends on the group and on the irreps of the shells.
checks/check_shell_ham.py uses this file for the group C1 (where the space recoupling is 1) against determinants.
Usage: python tools/gen_chain_patterns.py
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "checks"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402


def tolist(tree):
    return tree if isinstance(tree, int) else [tolist(tree[0]), tolist(tree[1]), tree[2]]


def shape_list(shape):
    return shape if isinstance(shape, int) else [shape_list(shape[0]), shape_list(shape[1])]


def cases(nops):
    import check_shell_ham as H
    out = []
    seen = set()
    for sh in itertools.product(range(nops), repeat=nops):
        ranks = tuple(sorted(set(sh)).index(x) for x in sh)
        if ranks in seen:
            continue
        seen.add(ranks)
        if nops == 4:
            a, b, c, d = ranks
            shells, kinds = [a, c, d, b], "ccaa"
            src = ((0, 3, 0), (1, 2, 0), 0)
        else:
            a, d = ranks
            shells, kinds = [a, d], "ca"
            src = (0, 1, 0)
        order, eps, groups, shape = H.chain_shape(shells, kinds)
        leaf = [1] * nops
        spin = []
        for ts in S.tree_labelings(S.SPIN, shape, leaf, root=0):
            v = S.tree_overlap(S.SPIN, ts, src, leaf)
            if abs(v) > 1e-12:
                spin.append({"tree": tolist(ts), "value": round(v, 13), "value_ssq": L.ssq(v)})
        out.append({"pattern": list(ranks), "order": order, "eps": eps,
                    "groups": [[s, "".join(kinds[p] for p in ps).upper(), ps] for s, ps in groups],
                    "shape": shape_list(shape), "spin": spin})
    return out


def main():
    two, one = cases(4), cases(2)
    t = {"format": L.FORMAT, "kind": "chains", "name": "chains of the Hamiltonian over the shells",
         "description": "the cases of coinciding and ordered shells for the one- and two-electron operators, with "
                        "the spin recoupling numbers",
         "convention": __doc__.split("Usage:")[0].strip(),
         "generator": "tools/gen_chain_patterns.py", "contract": L.CONTRACT,
         "lean": ["TensorRecouple (cprod_assoc, cprod_nine)", "TensorSwap (cprod_swap)", "TensorOp (uncoupled_expand)",
                  "OrbProd (orbProd_comp: the fermion sign)"],
         "two_electron": two, "one_electron": one}
    path = os.path.join(ROOT, "tables", "lf", "chain_patterns.json")
    L.dump(t, path)
    print(f"{len(two)} two-electron cases ({sum(len(c['spin']) for c in two)} spin trees), {len(one)} one-electron "
          f"cases -> {os.path.relpath(path, ROOT)}")


if __name__ == "__main__":
    main()
