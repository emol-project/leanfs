#!/usr/bin/env python3
"""The fields "axial" and "tensor2" for O(3) (hexpr R41; docs/SHELL_ENGINE.md section 26, item 1), in the form of the
point-group tables (section 19.3, 19.5 (b), contract 1.18). Writes tables/lf/rank_O3.json (kind "rank_O3"). Standard
library only.

O(3) is LS.sysO3 in the basis r of section 24, item 1, with the couplings B^t. Its irreps of the space part are the
orbital labels (L, parity); their names here are the spectroscopic letter of L (S P D F G H I K L M N O Q R T U V,
no J) followed by "o" for odd parity: S, So, P, Po, D, Do, ...
  * "pseudoscalar": So (L = 0, odd parity), the character det R;
  * "axial": the polar vector Po (L = 1, odd; the harmonics r of l = 1 in the order z, x, y) times So is the axial
    vector P (L = 1, even). B^t of Po (x) So -> P is the unit matrix (<1 q 0 0|1 q> = 1 and the factors i^(L mod 2) of
    t are the same for Po and P), so e_q are the unit vectors in the order (z, x, y), written as 3-vectors (x, y, z):
    the components of the axial vector are (l_z, l_x, l_y), without a factor i (section 26, item 1);
  * "tensor2": the tensor D (L = 2, even) in the order of r for l = 2 (z2, xz, yz, x2-y2, xy): the 3 x 3 matrices
    T_q of lfrank.CART2, sum_ab T_(q, ab) n_a n_b = sqrt(2/3) C^2_q(n), C^k_q = sqrt(4 pi/[k]) r_(k, q). "T_ssq" gives
    each entry exactly as a signed square.
The fields have the keys of the point-group tables, so a reader of those ("irrep", "polar", "polar_copy", "e";
"irrep", "copy", "T") reads them unchanged. "irreps" lists the four labels used, with L and the parity (0 even, 1 odd).
Usage: python tools/gen_rank_o3.py
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lfrank  # noqa: E402

PATH = os.path.join(ROOT, "tables", "lf", "rank_O3.json")
CONTRACT = "shell-contract/1"
NAMES = "SPDFGHIKLMNOQRTUV"
ZXY = ((0.0, 0.0, 1.0), (1.0, 0.0, 0.0), (0.0, 1.0, 0.0))
# CART2 exactly: entries 0, -1/sqrt6, 2/sqrt6, 1/sqrt2 as signed squares
SSQ = {0.0: "0", -lfrank.CART2[0][0][0]: "1/6", lfrank.CART2[0][0][0]: "-1/6", lfrank.CART2[0][2][2]: "2/3",
       lfrank.CART2[1][0][2]: "1/2", -lfrank.CART2[1][0][2]: "-1/2"}


def name(L, parity):
    return NAMES[L] + ("o" if parity else "")


def build():
    irreps = [{"label": name(L, p), "L": L, "parity": p} for L, p in ((0, 1), (1, 1), (1, 0), (2, 0))]
    axial = {"pseudoscalar": name(0, 1),
             "components": [{"irrep": name(1, 0), "polar": name(1, 1), "polar_copy": 0, "e": [list(v) for v in ZXY]}]}
    T = [[[float(x) for x in row] for row in M] for M in lfrank.CART2]
    tensor2 = [{"irrep": name(2, 0), "copy": 0, "T": T, "T_ssq": [[[SSQ[x] for x in row] for row in M] for M in T]}]
    doc = __doc__.split("Usage:")[0].strip()
    return {"format": "leanfs-table/1", "kind": "rank_O3", "name": "O3",
            "description": "the axial vector and the tensors of rank 2 of O(3) in the basis r, in the form of the fields "
                           "\"axial\" and \"tensor2\" of the point-group tables",
            "convention": doc, "generator": "tools/gen_rank_o3.py", "lean": [], "contract": CONTRACT,
            "system": "LS.sysO3", "basis": "r (docs/SHELL_ENGINE.md section 24, item 1), couplings B^t",
            "irreps": irreps, "axial": axial, "tensor2": tensor2}


def main():
    t = build()
    with open(PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(t, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    print(f"O3: pseudoscalar {t['axial']['pseudoscalar']}, axial {t['axial']['components'][0]['irrep']}, "
          f"tensor {t['tensor2'][0]['irrep']} -> {os.path.relpath(PATH, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
