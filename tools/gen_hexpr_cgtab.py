# Writes LeanFS/HexprCgTab.lean from the output of a Lean run that prints the lists of hexpr's one-orbital operators
# (opM) and the unitary couplings (cgK) as match cases: lake env lean tools/hexpr_cgtab_print.lean > gen.out (after
# HexprChainRep was built; to start from nothing, build it once with opM, cgK in place of opT, cgT). The table is data only; HexprChainRep proves that it agrees with opM and cgK.
# usage: python tools/gen_hexpr_cgtab.py gen.out LeanFS/HexprCgTab.lean
import sys, collections
src = open(sys.argv[1], encoding='utf-8').read().splitlines()
ops = [l for l in src if l.startswith('  | .')]
cgs = [l for l in src if l.startswith('  | ') and not l.startswith('  | .')]
bad = [tuple(int(x) for x in l.split(':')[1].split()) for l in src if l.startswith('-- not in Q4')]
groups = collections.OrderedDict()
for l in cgs:
    lhs, rhs = l[4:].split(' => ')
    a, b, p, q, q1, q2 = [int(x) for x in lhs.split(', ')]
    groups.setdefault((a, b, p), []).append((q, q1, q2, rhs))
out = []
out.append('import LeanFS.HexprModelOrb')
out.append('')
out.append('/-!')
out.append('# The lists of hexpr\'s one-orbital operators and the unitary couplings, as data (stage H5)')
out.append('')
out.append('Written by `tools/gen_hexpr_cgtab.py` from the values that Lean computes for `opM` and `cgK`; `HexprChainRep` proves')
out.append('that `opT` gives the operators (`rep_opT`) and that `cgTab` is `cgK` (`cgT_eq`). The numbers are')
out.append('`⟨a, b, c, d⟩ = a + b√2 + c√3 + d√6`; the states of an orbital are `e, u, d, f` (empty, `α`, `β`, both); the')
out.append('components `q` are counted from the highest (`q = J - M`), in the bases `v_q` of `Su2Racah`.')
out.append('-/')
out.append('')
out.append('namespace Hexpr')
out.append('')
out.append('/-- **hexpr\'s one-orbital operators on the four states** (zero coefficients left out). -/')
out.append('def opT : Op → ℕ → St → List (St × Q4)')
out.extend(ops)
out.append('  | _, _, _ => []')
out.append('')
for (a, b, p), rows in groups.items():
    out.append(f'def cgTab_{a}_{b}_{p} : ℕ → ℕ → ℕ → Q4')
    for q, q1, q2, rhs in rows:
        out.append(f'  | {q}, {q1}, {q2} => {rhs}')
    out.append('  | _, _, _ => Q4.zero')
    out.append('')
out.append('/-- **The unitary couplings** `a ⊗ b → a + b - 2p` in the bases `v_q` (zero outside the table). -/')
out.append('def cgTab : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Q4')
for (a, b, p) in groups:
    out.append(f'  | {a}, {b}, {p} => cgTab_{a}_{b}_{p}')
out.append('  | _, _, _ => fun _ _ _ => Q4.zero')
out.append('')
out.append('/-- The couplings of the table: `a ≤ 2`, `b ≤ 4`, without those whose norm is not in `Q4`. -/')
cond = ' ∧ '.join(f'¬(a = {a} ∧ b = {b} ∧ p = {p})' for a, b, p in bad)
out.append('def cgIn (a b p q : ℕ) : Prop :=')
out.append(f'  a ≤ 2 ∧ b ≤ 4 ∧ p ≤ min a b ∧ q ≤ a + b - 2 * p ∧ {cond}')
out.append('')
out.append('instance (a b p q : ℕ) : Decidable (cgIn a b p q) := by unfold cgIn; infer_instance')
out.append('')
out.append('end Hexpr')
open(sys.argv[2], 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
print(len(ops), 'operator cases,', len(cgs), 'coupling cases,', len(groups), 'couplings, not in Q4:', bad)
