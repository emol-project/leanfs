"""Stage 244 (step C4c-9): Schur's lemma for the 27s and the 77 of G2 (numerically).

Standard library only. Runs check_irr27.py, check_sym2.py and check_sym3.py silently and takes their strings
v_0, v_1, ... (the bases of (wedge^3 V7)_27, Sym^2_0 V7 and Sym^3_0 V7 used in Lean). In such a basis H is
diagonal with distinct eigenvalues, so a map commuting with g2 (hence with H) is diagonal, F v_k = d_k v_k, and
it commutes with a generator X iff d_j A_jk = A_jk d_k for the matrix A of X in the basis. The checks:

* for each of the three modules the d with d_j A_jk = A_jk d_k for all 14 generators of g2 form a line
  (the commutant is Q: G2Schur.schur_W27, schur_W27s, schur_W77);
* the two 27s have the same eigenvalues of H, in the same order, and the maps Sym^2_0 -> (wedge^3)_27 with
  F v_k = d_k v'_k and d_j A'_jk = A_jk d_k form a line (G2Schur.hom27_line);
* the tops v_0 have the eigenvalue 36 in both 27s (used in G2Schur.hom_top).

Control: with so(3) alone (L+, L-, Lz) the commutants have dimension 3, 3, 7, one per string.
"""
import contextlib
import io
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    g = {'__name__': 'loaded_' + name}
    argv = sys.argv
    sys.argv = [name]
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(open(os.path.join(HERE, name), encoding='utf-8').read(), name, 'exec'), g)
    except SystemExit:
        pass
    finally:
        sys.argv = argv
    assert g.get('ok'), name
    return g


ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-72s %s' % (name, 'ok' if cond else 'FAIL'))


def rank(rows, n):
    A = [[F(v) for v in r] for r in rows if any(r)]
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return r


def line_dim(As, Bs, n):
    """Dimension of {d : d_j B_jk = A_jk d_k for all pairs (A, B)}; A, B are the source and target matrices."""
    rows = []
    for A, B in zip(As, Bs):
        for j in range(n):
            for k in range(n):
                if A[j][k] != 0 or B[j][k] != 0:
                    r = [0] * n
                    r[j] += B[j][k]
                    r[k] -= A[j][k]
                    rows.append(r)
    return n - rank(rows, n)


# (wedge^3 V7)_27
g1 = load('check_irr27.py')
G1 = [g1['Lp'], g1['Lm'], g1['Lz']] + g1['Y']
A1 = []
for X in G1:
    R = g1['Rmat'](X)
    cols = [g1['expand'](g1['vm'](v, R)) for v in g1['V']]
    A1.append([[cols[k][j] for k in range(27)] for j in range(27)])

# Sym^2_0 V7
g2 = load('check_sym2.py')
A2 = []
for X in g2['BASIS']:
    cols = [g2['expand'](g2['act'](X, S)) for S in g2['V']]
    A2.append([[cols[k][j] for k in range(27)] for j in range(27)])

# Sym^3_0 V7
g3 = load('check_sym3.py')
A3 = []
for X in g3['BASIS']:
    cols = [g3['expand'](g3['act_c'](X, v)) for v in g3['V']]
    A3.append([[cols[k][j] for k in range(77)] for j in range(77)])

for name, A, n, ns in (('(wedge^3)_27', A1, 27, 3), ('Sym^2_0', A2, 27, 3), ('Sym^3_0', A3, 77, 7)):
    check('%s: the commutant of g2 (14 generators) is a line' % name, line_dim(A, A, n) == 1)
    check('control: %s, the commutant of so(3) has dimension %d' % (name, ns), line_dim(A[:3], A[:3], n) == ns)
check('the two 27s: the same eigenvalues of H in the same order', list(g1['HV']) == list(g2['HV']))
check('the tops have the eigenvalue 36 (hv 0 = hvS 0)', g1['HV'][0] == 36 and g2['HV'][0] == 36)
check('Hom_g2(Sym^2_0, (wedge^3)_27) is a line', line_dim(A2, A1, 27) == 1)
check('control: Hom_so(3)(Sym^2_0, (wedge^3)_27) has dimension 3', line_dim(A2[:3], A1[:3], 27) == 3)
print('all checks passed:', ok)
sys.exit(0 if ok else 1)
