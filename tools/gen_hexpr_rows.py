# Writes the rows of hexpr's chain table (checks/hexpr_rank2e_table.h, 222 rows) as Lean data with their kernel checks.
# usage: python tools/gen_hexpr_rows.py checks/hexpr_rank2e_table.h LeanFS [parts]
# It writes LeanFS/HexprRows1.lean, ... (the rows and their checks, in parts of about the same kernel time) and
# LeanFS/HexprRows.lean (the list of the rows and the theorem hexpr_rows). They belong to the library LeanFSHexpr.
# A row of the table: pattern (the orbitals that carry operators, bottom to top), type (k1 k2)K, the places of
# i, j, k, l in the pattern, and the chains (sgn, num, den, the operators, theta = 2s+1 after each orbital).
# In Lean: Row.mk m k1 k2 K i j k l chains, m + 1 orbitals, ranks doubled, a chain = ((sgn, num, den), operators,
# doubled ranks after the orbitals 1, ..., m - 1) (the rank after the last orbital is K).
import re, sys
src = open(sys.argv[1], encoding='utf-8').read()
pats = [(m.group(1), [int(x) for x in m.group(3).split(',')][:int(m.group(2))])
        for m in re.finditer(r'\{ "(case\w+)", (\d), \{ ([\d, ]+) \} \}', src)]
K1, K2, KK = [0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 1, 2]
RANK = {'I': 0, 'C': 1, 'A': 1, 'CAS': 0, 'CAT': 2, 'CCS': 0, 'AAS': 0, 'CCA': 1, 'CAA': 1, 'CCAA': 0}
LA, RA = '⟨', '⟩'
rows = []
for m in re.finditer(r'\{ (\d+), (\d), \{ (\d), (\d), (\d), (\d) \}, (\d), \{(.*?)\n  \} \}', src, re.S):
    chains = [(int(c.group(1)), int(c.group(2)), int(c.group(3)), c.group(4).replace(' ', '').split(','),
               [int(x) for x in c.group(5).split(',')])
              for c in re.finditer(r'\{\s*[-\d.e]+,\s*(-?\d+),\s*(\d+),\s*(\d+), \{ ([\w, ]+) \}, \{ ([\d, ]+) \} \}', m.group(8))]
    assert len(chains) == int(m.group(7))
    rows.append((int(m.group(1)), int(m.group(2)), [int(m.group(i)) for i in (3, 4, 5, 6)], chains))
assert len(rows) == 222
NP = int(sys.argv[3]) if len(sys.argv) > 3 else 8
items = []
for n, (pat, typ, lab, chains) in enumerate(rows):
    name, cells = pats[pat]
    ncell = len(cells)
    K = 2 * KK[typ]
    chs = []
    for sg, num, den, codes, thetas in chains:
        ops = [c[3:] for c in codes[:ncell]]
        th = [t - 1 for t in thetas[:ncell]]
        assert th[0] == RANK[ops[0]] and th[-1] == K
        chs.append('((%s, %d, %d), [%s], [%s])' % (sg if sg > 0 else '(%d)' % sg, num, den,
                                                   ', '.join('.' + o for o in ops), ', '.join(str(t) for t in th[1:])))
    nm = 'row%03d' % n
    txt = ['/-- %s, type (%d %d)%d, the places of i, j, k, l: %s. -/' % (name, K1[typ], K2[typ], KK[typ], ' '.join(map(str, lab))),
           'def %s : Row := %s%d, %d, %d, %d, %d, %d, %d, %d,' % (nm, LA, ncell - 1, 2 * K1[typ], 2 * K2[typ], K, *lab),
           '  [' + ',\n   '.join(chs) + ']' + RA,
           'theorem %s_ok : %s.check = true := by decide +kernel' % (nm, nm), '']
    items.append((nm, 4 ** ncell * (K + 1), txt))
# parts of about the same weight, in the order of the table
total = sum(w for _, w, _ in items)
parts = [[] for _ in range(NP)]
acc = 0
for it in items:
    parts[min(NP - 1, acc * NP // total)].append(it)
    acc += it[1]
for q, part in enumerate(parts, start=1):
    out = ['import LeanFS.HexprTable', '', '/-!',
           '# Rows %s to %s of hexpr\'s chain table, checked by the kernel (stage H5)' % (part[0][0][3:], part[-1][0][3:]), '',
           'Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr\'s',
           '`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of',
           '`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with',
           'the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.',
           '-/', '', 'namespace Hexpr', '', 'set_option maxRecDepth 100000', '']
    for _, _, txt in part: out.extend(txt)
    out.append('end Hexpr')
    open('%s/HexprRows%d.lean' % (sys.argv[2], q), 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
names = [nm for nm, _, _ in items]
out = ['import LeanFS.HexprRows%d' % q for q in range(1, NP + 1)]
out += ['', '/-!', '# The 222 rows of hexpr\'s chain table are identities of operators (stage H5)', '',
        'Written by `tools/gen_hexpr_rows.py`. The rows and their kernel checks are in `HexprRows1`, ...; here is their list',
        'and the theorem `hexpr_rows`.', '-/', '', 'namespace Hexpr', '']
chunks = [names[i:i + 12] for i in range(0, len(names), 12)]
for c, ch in enumerate(chunks):
    out.append('def hexprRows_%d : List Row := [%s]' % (c, ', '.join(ch)))
    out.append('')
    out.append('lemma hexpr_rows_%d : ∀ r ∈ hexprRows_%d, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by' % (c, c))
    for nm in ch:
        out.append('  refine List.forall_mem_cons.2 ⟨Row.sound _ %s_ok, ?_⟩' % nm)
    out.append('  exact fun _ h => absurd h List.not_mem_nil')
    out.append('')
out.append('/-- The rows of the table. -/')
out.append('def hexprRows : List Row :=')
out.append('  ' + ' ++ '.join('hexprRows_%d' % c for c in range(len(chunks))))
out.append('')
out.append('/-- **Every row of hexpr\'s chain table is an identity of operators** on the Fock space of its orbitals: the')
out.append('two-electron spin tensor `tgtBlk` is the combination `Row.rhsBlk` of the chains. -/')
out.append('theorem hexpr_rows : ∀ r ∈ hexprRows, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by')
out.append('  unfold hexprRows')
for c in range(len(chunks) - 1, 0, -1):
    out.append('  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_%d⟩' % c)
out.append('  exact hexpr_rows_0')
out.append('')
out.append('lemma hexprRows_length : hexprRows.length = 222 := by')
out.append('  simp only [hexprRows, List.length_append, ' + ', '.join('hexprRows_%d' % c for c in range(len(chunks))) + ', List.length_cons, List.length_nil]')
out.append('')
out.append('end Hexpr')
open('%s/HexprRows.lean' % sys.argv[2], 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
print(len(names), 'rows;', [len(p_) for p_ in parts], 'weights', [sum(w for _, w, _ in p_) for p_ in parts])
