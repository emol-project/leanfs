import LeanFS.LinPi
import LeanFS.PhysNorm
import LeanFS.TwoShellJJ
import LeanFS.OStarHerm

/-!
# The shell `jⁿ` with quasi-spin, `j` half-integer (relativistic stage, step 4a)

The atomic shell `jⁿ` of jj coupling is the system `sysSU2` with one shell `V m`, `m = 2j` odd, `N = m + 1`
orbitals, and no spin factor. The quasi-spin theorems of `QuasiSpinNorm`, `ShellQS`, `ShellSen`, `ShellON` hold for
any shell with an antisymmetric nondegenerate invariant form; here they are stated for `jⁿ`.

* `βj` : the form `β_t(u, w) = hStd(T u, w)` of the shell; `βj_eq` : it is `(m + 1)` times Lean's form `bl`.
* `tr_comm'`, `hStd_pos`, `hStd_invS` : time reversal is central; the physical form `hStd` is positive and invariant.
* `βj_anti` : **for `m` odd `β_t` is antisymmetric** (`bl_antisym`); `βj_nondeg`, `βj_inv` : nondegenerate and
  invariant; `bj`, `bsj`, `hbj`, `βj_dual` : the standard orthonormal basis of the shell and its dual basis.
* `DP0`, `DP1`, `DPs` : conventions of `0` electrons, of one electron (the shell itself) and of the primitive states
  (they exist, `exP`).
* **`exists_senConv_j`** : **orthonormal seniority conventions of `jⁿ` exist for all `2n ≤ 2j + 1`**
  (`exists_senConv_on`).
* **`jcre_same`, `jcre_down`** : in the seniority conventions built from any conventions `DP0`, `DP1`, `DPs` of the
  shell, the reduced element of `a†` depends on the number of electrons only through the quasi-spin factor:
  `(v, k) → (v + 1, k)` is `√((2j + 1 - 2v - 2k)/(2j + 1 - 2v))` times `v → v + 1`, and `(v + 1, k) → (v, k + 1)` is
  `√(k + 1)` times `(v + 1, 0) → (v, 1)` (`cre_same_shell`, `cre_down_shell`). Here `n = v + 2k` electrons have
  seniority `v` and quasi-spin `Q = (2j + 1 - 2v)/4`.

The chain over several `j` shells is `Sys.shell_tower_red` with `sysSU2`, and its 9-Γ is the 9j (`nineU_ninej`).
-/

open TensorProduct exteriorPower Corep

namespace Su2Corep

open RacahGeneral Su2Coupling

variable (m : ℕ)

/-- Time reversal is central in `Gr`. -/
lemma tr_comm' (g : Gr) : tr * g = g * tr :=
  Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul]; simp [tr]) (by rw [Prod.snd_mul, Prod.snd_mul, mul_comm])

/-- The orthonormal standard basis of `V m`. -/
noncomputable def bj : Module.Basis (Fin (m + 1)) ℂ (V m) :=
  basisON (std m) (hStd_std m) (by rw [Fintype.card_fin, finrank_V])

lemma hbj (a b : Fin (m + 1)) : hStd m (bj m a) (bj m b) = if a = b then 1 else 0 := by
  rw [bj, basisON_apply, basisON_apply, hStd_std]

lemma hStd_pos : IsPosHerm (hStd m) := posHerm_of_basis (bj m) (hbj m)

lemma hStd_invS : InvS (spin m) (hStd m) := fun g u w => hStd_inv m g u w

/-- The form of the shell, `β_t(u, w) = hStd(T u, w)`. -/
noncomputable def βj : Bil (V m) := βt (spin m) (hStd m) tr anti_tr

/-- `β_t = (m + 1) bl`. -/
lemma βj_eq : βj m = ((m : ℂ) + 1) • bl m := βt_hStd m

/-- **For `m` odd (`j` half-integer) the form is antisymmetric.** -/
lemma βj_anti {m : ℕ} (hm : Odd m) (u w : V m) : βj m w u = -βj m u w := by
  rw [βj_eq, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    bl_antisym hm, smul_neg]

lemma βj_nondeg {m : ℕ} (hm : Odd m) : Nondeg (βj m) := fun w hw =>
  βt_nondeg (ρ := spin m) (hStd_pos m) anti_tr w fun u => by
    change βj m w u = 0
    rw [βj_anti hm, hw u, neg_zero]

lemma βj_inv : Inv (spin m) (βj m) := βt_inv anti_tr (hStd_inv m) tr_comm'

/-- The dual basis, `T⁻¹` of the standard basis. -/
noncomputable def bsj : Fin (m + 1) → V m := fun i => (spin m).op tr⁻¹ (bj m i)

lemma βj_dual (a b : Fin (m + 1)) : βj m (bsj m a) (bj m b) = if a = b then 1 else 0 :=
  βt_dual anti_tr (bj m) (hbj m) a b

/-! ### Conventions -/

/-- **No electrons**: the channel `0`. -/
noncomputable def DP0 : Decomp (extCor grading (spin m) 0) spin (fun x => {_i : Unit // 0 = x}) :=
  (self 0).pull (vacIso m).symm (Comm.symm (f := vacIso m) (comm_vacIso m))

/-- **One electron**: the shell `V m` itself. -/
noncomputable def DP1 : Decomp (extCor grading (spin m) 1) spin (fun x => {_i : Unit // m = x}) :=
  (self m).pull (oneEquiv ℂ (V m)) (comm_one grading (spin m))

variable {m} (hm : Odd m)

/-- Conventions of the primitive states exist. -/
theorem exP (k : ℕ) : ∃ (n : ℕ) (cls : Fin n → ℕ), Nonempty (Decomp (subCor (extCor grading (spin m) (k + 2)) _
    (prim_inv (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) (m := k))) spin
      (fun x => {i : Fin n // cls i = x})) := by
  obtain ⟨n, cls, ⟨D⟩⟩ := exists_ext grading distinct (self m) (fun x => coup m x) (k + 1)
  exact exists_sub D distinct _ (comm_subCor _ _ _) Subtype.val_injective

/-- The labels of the primitive states. -/
noncomputable def kP (k : ℕ) : ℕ := (exP hm k).choose

/-- The channels of the primitive states. -/
noncomputable def clsP (k : ℕ) : Fin (kP hm k) → ℕ := (exP hm k).choose_spec.choose

/-- **Conventions of the primitive states.** -/
noncomputable def DPs (k : ℕ) : Decomp (subCor (extCor grading (spin m) (k + 2)) _
    (prim_inv (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) (m := k))) spin
      (fun x => {i : Fin (kP hm k) // clsP hm k i = x}) :=
  (exP hm k).choose_spec.choose_spec.some

/-- **Orthonormal seniority conventions of `jⁿ` exist**, `2n ≤ 2j + 1`: gauges of `DP0`, `DP1`, `DPs` such that all
`senConv n` have the Gram matrices `1` for `extForm βj n` and the forms `β_t` of the channels. -/
theorem exists_senConv_j :
    type_of% (exists_senConv_on (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) (DP0 m) (DP1 m)
      (DPs hm) (bj m) (hbj m) anti_tr tr_comm' rfl distinct (fun _ _ hf => endo_real hf) hStd_pos hStd_invS) :=
  exists_senConv_on (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) (DP0 m) (DP1 m)
    (DPs hm) (bj m) (hbj m) anti_tr tr_comm' rfl distinct (fun _ _ hf => endo_real hf) hStd_pos hStd_invS

/-! ### The quasi-spin factors of `a†` in `jⁿ` -/

variable {RP0 RP1 : ℕ → Type} {RPs : ℕ → ℕ → Type}
  [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ k x, Fintype (RPs k x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ k x, DecidableEq (RPs k x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ k, Fintype (Σ x, RPs k x)]
  (D0 : Decomp (extCor grading (spin m) 0) spin RP0) (D1 : Decomp (extCor grading (spin m) 1) spin RP1)
  (Ds : ∀ k, Decomp (subCor (extCor grading (spin m) (k + 2)) _
    (prim_inv (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) (m := k))) spin (RPs k))

set_option hygiene false in
local notation "DJ" => senConv (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) D0 D1 Ds

/-- **Seniority up in `jⁿ`**: from `(v, k)` to `(v + 1, k)` the reduced element of `a†` is
`√((2j + 1 - 2v - 2k)/(2j + 1 - 2v))` times the element from `v` to `v + 1` electrons. -/
theorem jcre_same {v k : ℕ} (h : 2 * (v + 1 + 2 * k) ≤ m + 1) {f g : ℕ} (t₀ : senLab RP0 RP1 RPs v f)
    (ht : senLab.dep v t₀ = 0) (r₀ : senLab RP0 RP1 RPs (v + 1) g) (hr : senLab.dep (v + 1) r₀ = 0)
    (ta : Lab m f g) (w : V g) :
    (rmat ((DJ (v + 2 * k) (by omega)).rtree sysSU2.distinct fun x => sysSU2.coup m x) (DJ (v + 1 + 2 * k) h)
      ⟨creBlk LinearMap.id (v + 2 * k) (v + 1 + 2 * k), comm_creBlk Comm.id _ _⟩ g (senLab.up r₀ k)
        ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt ((((m + 1 : ℕ) : ℝ) - 2 * v - 2 * k) / (((m + 1 : ℕ) : ℝ) - 2 * v)) : ℝ) : ℂ) •
        (rmat ((DJ v (by omega)).rtree sysSU2.distinct fun x => sysSU2.coup m x) (DJ (v + 1) (by omega))
          ⟨creBlk LinearMap.id v (v + 1), comm_creBlk Comm.id _ _⟩ g r₀ ⟨f, t₀, ta⟩).1 w :=
  sysSU2.cre_same_shell (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) D0 D1 Ds Comm.id
    h t₀ ht r₀ hr ta w

/-- **Seniority down in `jⁿ`**: from `(v + 1, k)` to `(v, k + 1)` the reduced element of `a†` is `√(k + 1)` times
the element from `(v + 1, 0)` to `(v, 1)`. -/
theorem jcre_down {v k : ℕ} (h : 2 * (v + 2 * (k + 1)) ≤ m + 1) {f g : ℕ} (t₀ : senLab RP0 RP1 RPs (v + 1) f)
    (ht : senLab.dep (v + 1) t₀ = 0) (r₀ : senLab RP0 RP1 RPs v g) (hr : senLab.dep v r₀ = 0)
    (ta : Lab m f g) (w : V g) :
    (rmat ((DJ (v + 1 + 2 * k) (by omega)).rtree sysSU2.distinct fun x => sysSU2.coup m x) (DJ (v + 2 * (k + 1)) h)
      ⟨creBlk LinearMap.id (v + 1 + 2 * k) (v + 2 * (k + 1)), comm_creBlk Comm.id _ _⟩ g (senLab.up r₀ (k + 1))
        ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) •
        (rmat ((DJ (v + 1) (by omega)).rtree sysSU2.distinct fun x => sysSU2.coup m x) (DJ (v + 2 * 1) (by omega))
          ⟨creBlk LinearMap.id (v + 1) (v + 2 * 1), comm_creBlk Comm.id _ _⟩ g (senLab.up r₀ 1) ⟨f, t₀, ta⟩).1 w :=
  sysSU2.cre_down_shell (bj m) (bsj m) (βj_anti hm) (βj_nondeg hm) (βj_dual m) (βj_inv m) D0 D1 Ds Comm.id
    h t₀ ht r₀ hr ta w

end Su2Corep
