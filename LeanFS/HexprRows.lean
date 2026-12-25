import LeanFS.HexprRows1
import LeanFS.HexprRows2
import LeanFS.HexprRows3
import LeanFS.HexprRows4
import LeanFS.HexprRows5
import LeanFS.HexprRows6
import LeanFS.HexprRows7
import LeanFS.HexprRows8

/-!
# The 222 rows of hexpr's chain table are identities of operators (stage H5)

Written by `tools/gen_hexpr_rows.py`. The rows and their kernel checks are in `HexprRows1`, ...; here is their list
and the theorem `hexpr_rows`.
-/

namespace Hexpr

def hexprRows_0 : List Row := [row000, row001, row002, row003, row004, row005, row006, row007, row008, row009, row010, row011]

lemma hexpr_rows_0 : ∀ r ∈ hexprRows_0, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row000_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row001_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row002_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row003_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row004_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row005_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row006_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row007_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row008_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row009_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row010_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row011_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_1 : List Row := [row012, row013, row014, row015, row016, row017, row018, row019, row020, row021, row022, row023]

lemma hexpr_rows_1 : ∀ r ∈ hexprRows_1, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row012_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row013_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row014_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row015_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row016_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row017_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row018_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row019_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row020_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row021_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row022_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row023_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_2 : List Row := [row024, row025, row026, row027, row028, row029, row030, row031, row032, row033, row034, row035]

lemma hexpr_rows_2 : ∀ r ∈ hexprRows_2, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row024_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row025_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row026_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row027_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row028_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row029_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row030_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row031_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row032_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row033_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row034_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row035_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_3 : List Row := [row036, row037, row038, row039, row040, row041, row042, row043, row044, row045, row046, row047]

lemma hexpr_rows_3 : ∀ r ∈ hexprRows_3, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row036_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row037_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row038_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row039_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row040_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row041_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row042_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row043_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row044_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row045_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row046_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row047_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_4 : List Row := [row048, row049, row050, row051, row052, row053, row054, row055, row056, row057, row058, row059]

lemma hexpr_rows_4 : ∀ r ∈ hexprRows_4, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row048_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row049_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row050_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row051_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row052_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row053_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row054_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row055_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row056_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row057_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row058_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row059_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_5 : List Row := [row060, row061, row062, row063, row064, row065, row066, row067, row068, row069, row070, row071]

lemma hexpr_rows_5 : ∀ r ∈ hexprRows_5, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row060_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row061_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row062_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row063_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row064_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row065_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row066_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row067_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row068_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row069_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row070_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row071_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_6 : List Row := [row072, row073, row074, row075, row076, row077, row078, row079, row080, row081, row082, row083]

lemma hexpr_rows_6 : ∀ r ∈ hexprRows_6, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row072_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row073_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row074_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row075_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row076_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row077_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row078_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row079_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row080_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row081_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row082_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row083_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_7 : List Row := [row084, row085, row086, row087, row088, row089, row090, row091, row092, row093, row094, row095]

lemma hexpr_rows_7 : ∀ r ∈ hexprRows_7, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row084_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row085_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row086_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row087_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row088_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row089_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row090_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row091_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row092_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row093_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row094_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row095_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_8 : List Row := [row096, row097, row098, row099, row100, row101, row102, row103, row104, row105, row106, row107]

lemma hexpr_rows_8 : ∀ r ∈ hexprRows_8, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row096_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row097_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row098_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row099_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row100_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row101_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row102_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row103_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row104_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row105_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row106_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row107_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_9 : List Row := [row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119]

lemma hexpr_rows_9 : ∀ r ∈ hexprRows_9, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row108_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row109_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row110_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row111_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row112_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row113_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row114_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row115_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row116_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row117_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row118_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row119_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_10 : List Row := [row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131]

lemma hexpr_rows_10 : ∀ r ∈ hexprRows_10, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row120_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row121_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row122_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row123_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row124_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row125_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row131_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_11 : List Row := [row132, row133, row134, row135, row136, row137, row138, row139, row140, row141, row142, row143]

lemma hexpr_rows_11 : ∀ r ∈ hexprRows_11, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row132_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row133_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row134_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row135_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row136_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row137_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row138_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row139_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row140_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row141_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row142_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row143_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_12 : List Row := [row144, row145, row146, row147, row148, row149, row150, row151, row152, row153, row154, row155]

lemma hexpr_rows_12 : ∀ r ∈ hexprRows_12, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row144_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row145_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row146_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row147_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row148_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row149_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row150_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row151_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row152_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row153_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row154_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row155_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_13 : List Row := [row156, row157, row158, row159, row160, row161, row162, row163, row164, row165, row166, row167]

lemma hexpr_rows_13 : ∀ r ∈ hexprRows_13, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row156_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row157_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row158_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row159_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row160_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row161_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row162_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row163_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row164_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row165_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row166_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row167_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_14 : List Row := [row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178, row179]

lemma hexpr_rows_14 : ∀ r ∈ hexprRows_14, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row168_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row169_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row170_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row171_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row172_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row173_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row174_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row175_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row176_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row177_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row178_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row179_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_15 : List Row := [row180, row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191]

lemma hexpr_rows_15 : ∀ r ∈ hexprRows_15, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row180_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row181_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row182_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row183_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row184_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row185_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row186_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row187_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row188_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row189_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row190_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row191_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_16 : List Row := [row192, row193, row194, row195, row196, row197, row198, row199, row200, row201, row202, row203]

lemma hexpr_rows_16 : ∀ r ∈ hexprRows_16, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row192_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row193_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row194_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row195_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row196_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row197_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row198_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row199_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row200_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row201_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row202_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row203_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_17 : List Row := [row204, row205, row206, row207, row208, row209, row210, row211, row212, row213, row214, row215]

lemma hexpr_rows_17 : ∀ r ∈ hexprRows_17, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row204_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row205_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row206_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row207_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row208_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row209_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row210_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row211_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row212_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row213_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row214_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row215_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

def hexprRows_18 : List Row := [row216, row217, row218, row219, row220, row221]

lemma hexpr_rows_18 : ∀ r ∈ hexprRows_18, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  refine List.forall_mem_cons.2 ⟨Row.sound _ row216_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row217_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row218_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row219_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row220_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨Row.sound _ row221_ok, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- The rows of the table. -/
def hexprRows : List Row :=
  hexprRows_0 ++ hexprRows_1 ++ hexprRows_2 ++ hexprRows_3 ++ hexprRows_4 ++ hexprRows_5 ++ hexprRows_6 ++ hexprRows_7 ++ hexprRows_8 ++ hexprRows_9 ++ hexprRows_10 ++ hexprRows_11 ++ hexprRows_12 ++ hexprRows_13 ++ hexprRows_14 ++ hexprRows_15 ++ hexprRows_16 ++ hexprRows_17 ++ hexprRows_18

/-- **Every row of hexpr's chain table is an identity of operators** on the Fock space of its orbitals: the
two-electron spin tensor `tgtBlk` is the combination `Row.rhsBlk` of the chains. -/
theorem hexpr_rows : ∀ r ∈ hexprRows, r.Valid ∧ tgtBlk r.m r.k1 r.k2 r.K r.i r.j r.k r.l = r.rhsBlk := by
  unfold hexprRows
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_18⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_17⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_16⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_15⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_14⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_13⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_12⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_11⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_10⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_9⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_8⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_7⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_6⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_5⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_4⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_3⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_2⟩
  refine List.forall_mem_append.2 ⟨?_, hexpr_rows_1⟩
  exact hexpr_rows_0

lemma hexprRows_length : hexprRows.length = 222 := by
  simp only [hexprRows, List.length_append, hexprRows_0, hexprRows_1, hexprRows_2, hexprRows_3, hexprRows_4, hexprRows_5, hexprRows_6, hexprRows_7, hexprRows_8, hexprRows_9, hexprRows_10, hexprRows_11, hexprRows_12, hexprRows_13, hexprRows_14, hexprRows_15, hexprRows_16, hexprRows_17, hexprRows_18, List.length_cons, List.length_nil]

end Hexpr
