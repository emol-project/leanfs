import LeanFS.CParNine
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The abelian point groups: the cyclic double groups `Z_N` and `Z_N × C_i` (stage 218)

The 13 crystallographic point groups whose double groups are abelian are `C₁`, `C_i`, `C_s`, `C₂`, `C₂ₕ`, `C₃`,
`S₆`, `C₄`, `S₄`, `C₄ₕ`, `C₆`, `C₃ₕ`, `C₆ₕ` (`D₂`, `C₂ᵥ`, `D₂ₕ` are abelian, but their double groups are `D₂*`,
`PointGroups`). `check_abelian_pg.py` generates them in SU(2) with a parity, as `check_point_groups.py` does, and
finds `G* = Z_N` or `Z_N × C_i`:

| `G*` | groups |
|---|---|
| `Z₂`, `Z₂ × C_i` | `C₁`; `C_i` |
| `Z₄`, `Z₄ × C_i` | `C₂`, `C_s`; `C₂ₕ` |
| `Z₆`, `Z₆ × C_i` | `C₃`; `S₆` |
| `Z₈`, `Z₈ × C_i` | `C₄`, `S₄`; `C₄ₕ` |
| `Z₁₂`, `Z₁₂ × C_i` | `C₆`, `C₃ₕ`; `C₆ₕ` |

(in general `C_n = Z_{2n}`, `S_{2n} = Z_{4n}` for `n` even and `Z_{2n} × C_i` for `n` odd, `C_nh = Z_{2n} × C_i` for
`n` even and `Z_{4n}` for `n` odd). The state `|j m⟩` lies in the channel `k = -2m mod N` of `C_n = Z_{2n}`.

Here `Z_N` is `Multiplicative (ZMod N)`, without time reversal: time reversal maps `χ_k` to `χ_{-k}`, so the channels
with `2k ≠ 0` pair into corepresentations with `D = ℂ`, which are left out as for `T*` and `D_n*`, `n` odd (`CNine`).

* `chi k` : the channel `g ↦ e^{2πi k g / N}` on `ℂ` (`ZMod.toCircle`); **`distinct`** : the `N` channels are
  irreducible and pairwise inequivalent.
* `coup` : the coupling `χ_k ⊗ χ_l → χ_{k+l}`, `z ⊗ w ↦ z w`; **`csysZ N`** : **`Z_N` as a complex system**
  (`CMSys`).
* **`recL_one`, `recW_one`, `swap_one`** : with these couplings **every recoupling number and every exchange is
  `1`**; **`nine_one`** : **so is every 9-Γ** (`CMSys.nine_sum`).
* **`csysZi N`** : `Z_N × C_i` (`CMSys.par`); `nine_one_i` : its 9-Γ are `1` too (`CMSys.par_nine`).
-/

open TensorProduct Corep

namespace AbelPG

variable (N : ℕ) [NeZero N]

/-- The cyclic group `Z_N`. -/
abbrev G := Multiplicative (ZMod N)

/-- All elements are linear. -/
abbrev lin : G N → Bool := fun _ => false

/-- `e(j) = e^{2πij/N}`. -/
noncomputable abbrev ex (j : ZMod N) : ℂ := (ZMod.toCircle j : ℂ)

lemma ex_add (i j : ZMod N) : ex N (i + j) = ex N i * ex N j := by
  rw [ex, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma ex_zero : ex N 0 = 1 := by rw [ex, AddChar.map_zero_eq_one, Circle.coe_one]

/-- The channel `χ_k`: `g ↦ e^{2πi k g / N}`. -/
noncomputable def chi (k : ZMod N) : Cor (lin N) ℂ where
  op :=
    { toFun := fun g => (LinearMap.lsmul ℂ ℂ (ex N (k * Multiplicative.toAdd g))).restrictScalars ℝ
      map_one' := by
        refine LinearMap.ext fun z => ?_
        change ex N (k * Multiplicative.toAdd 1) * z = z
        rw [toAdd_one, mul_zero, ex_zero, one_mul]
      map_mul' := fun g h => by
        refine LinearMap.ext fun z => ?_
        change ex N (k * Multiplicative.toAdd (g * h)) * z = ex N (k * Multiplicative.toAdd g) *
          (ex N (k * Multiplicative.toAdd h) * z)
        rw [toAdd_mul, mul_add, ex_add, mul_assoc] }
  semilinear g c v := by
    change ex N (k * Multiplicative.toAdd g) * (c * v) = c * (ex N (k * Multiplicative.toAdd g) * v)
    ring

lemma chi_op (k : ZMod N) (g : G N) (z : ℂ) :
    (chi N k).op g z = ex N (k * Multiplicative.toAdd g) * z := rfl

/-- **The `N` channels are irreducible and pairwise inequivalent.** -/
theorem distinct : Distinct (chi N) := by
  refine ⟨fun k => ⟨inferInstance, fun p _ => eq_bot_or_eq_top p⟩, fun k l h f hf hb => ?_⟩
  have h1 := hf (Multiplicative.ofAdd 1) 1
  rw [chi_op, chi_op, ← smul_eq_mul, map_smul, smul_eq_mul] at h1
  have h0 : f 1 ≠ 0 := fun q => one_ne_zero (hb.1 (q.trans (map_zero f).symm))
  have h2 := mul_right_cancel₀ h0 h1
  rw [toAdd_ofAdd, mul_one, mul_one] at h2
  exact h (ZMod.injective_toCircle (Circle.coe_inj.mp h2))

/-- The labels: one label in the channel `k`. -/
abbrev Lab (k : ZMod N) (n : ZMod N) := {_u : Unit // n = k}

instance (k : ZMod N) : Fintype (Σ n, Lab N k n) :=
  ⟨{⟨k, (), rfl⟩}, by rintro ⟨n, u, rfl⟩; simp⟩

instance (k : ZMod N) : Subsingleton (Σ n, Lab N k n) :=
  ⟨by rintro ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl⟩

/-- The labels of `χ_x ⊗ χ_y → χ_z`. -/
abbrev L (x y : ZMod N) := Lab N (x + y)

/-- A coupling onto one channel is complete. -/
noncomputable def single {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor (lin N) W} (k : ZMod N)
    (e : W ≃ₗ[ℂ] ℂ) (he : Comm ω (chi N k) e.toLinearMap) : Decomp ω (chi N) (Lab N k) where
  a _ _ := e.toLinearMap
  b _ _ := e.symm.toLinearMap
  ha n r := by obtain ⟨u, rfl⟩ := r; exact he
  hb n r := by obtain ⟨u, rfl⟩ := r; exact Comm.symm he
  complete w := by
    have : (Finset.univ : Finset (Σ n, Lab N k n)) = {⟨k, (), rfl⟩} := rfl
    rw [this, Finset.sum_singleton]
    exact e.symm_apply_apply w
  orth n r s v := by
    rw [ite_eq_left (Subsingleton.elim r s)]
    exact e.apply_symm_apply v

/-- `χ_k ⊗ χ_l → χ_{k+l}`, `z ⊗ w ↦ z w`. -/
noncomputable def coup (k l : ZMod N) : Decomp ((chi N k).tprod (chi N l)) (chi N) (L N k l) :=
  single N (k + l) (TensorProduct.lid ℂ ℂ) (comm_of_tmul fun g z w => by
    change (ex N (k * Multiplicative.toAdd g) * z) * (ex N (l * Multiplicative.toAdd g) * w) =
      ex N ((k + l) * Multiplicative.toAdd g) * (z * w)
    rw [add_mul, ex_add]
    ring)

/-- **`Z_N` as a complex system of couplings.** -/
noncomputable def csysZ : CMSys (chi N) (L N) := CMSys.ofLin (fun _ => rfl) (distinct N) (coup N)

lemma a_apply {x y z : ZMod N} (p : L N x y z) (t : ℂ ⊗[ℂ] ℂ) :
    ((csysZ N).coup x y).a z p t = TensorProduct.lid ℂ ℂ t := rfl

lemma b_apply {x y z : ZMod N} (p : L N x y z) (v : ℂ) :
    ((csysZ N).coup x y).b z p v = 1 ⊗ₜ v := rfl

/-- **Every recoupling number `κ_L` is `1`.** -/
theorem recL_one {e x y x' z₀ z : ZMod N} (p₁ : L N e x x') (q : L N x' y z) (p₀ : L N x y z₀)
    (p : L N e z₀ z) : (csysZ N).IsRecL p₁ q p₀ p 1 := fun v => by
  simp only [b_apply, LinearMap.lTensor_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, a_apply,
    TensorProduct.lid_tmul, one_smul]

/-- **Every recoupling number `κ_W` is `1`.** -/
theorem recW_one {e₁ e₂ π z₀ z₁ z : ZMod N} (l : L N e₁ e₂ π) (p' : L N e₂ z₀ z₁) (p : L N e₁ z₁ z)
    (q : L N π z₀ z) : (csysZ N).IsRecW l p' p q 1 := fun v => by
  simp only [b_apply, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, a_apply,
    TensorProduct.lid_tmul, one_smul]

/-- **Every exchange is `1`.** -/
theorem swap_one {x y z : ZMod N} (p : L N x y z) (q : L N y x z) : (csysZ N).IsSwap p q 1 := fun v => by
  simp only [b_apply, TensorProduct.comm_tmul, a_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one, one_mul]


omit [NeZero N] in
lemma sum_lab {k n : ZMod N} [Fintype (Lab N k n)] (f : Lab N k n → ℂ) (h : n = k) :
    ∑ x, f x = f ⟨(), h⟩ := Fintype.sum_subsingleton f _

omit [NeZero N] in
lemma sum_sig {k : ZMod N} [Fintype (Σ n, Lab N k n)] (f : (Σ n, Lab N k n) → ℂ) :
    ∑ x, f x = f ⟨k, (), rfl⟩ := Fintype.sum_subsingleton f _

/-- **Every 9-Γ is `1`.** -/
theorem nine_one (e₁ e₂ e₃ e₄ u : ZMod N) {x z x' z' : ZMod N} (r : L N e₁ e₂ x) (s : L N e₃ e₄ z)
    (t : L N x z u) (r' : L N e₁ e₃ x') (s' : L N e₂ e₄ z') (t' : L N x' z' u) (v : ℂ) :
    (nine (csysZ N).distinct ((csysZ N).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v = v := by
  rw [(csysZ N).nine_sum u r s t r' s' t' (κ₁ := fun _ _ _ => 1) (fun _ q p => recL_one N q p s t)
    (W := fun _ _ _ _ _ => 1) (fun _ q _ l m => recW_one N r l m q) (sw := fun _ _ _ => 1)
    (fun _ l l' => swap_one N l l') (κ := fun _ _ _ _ _ => 1) (fun _ q' _ l' m => recL_one N r' q' l' m)
    (W' := fun _ _ _ => 1) (fun _ q' p => recW_one N q' s' t' p)]
  obtain ⟨_, rfl⟩ := r
  obtain ⟨_, rfl⟩ := s
  obtain ⟨_, rfl⟩ := r'
  obtain ⟨_, rfl⟩ := s'
  obtain ⟨_, rfl⟩ := t
  obtain ⟨_, ht'⟩ := t'
  simp only [mul_one]
  rw [Finset.sum_eq_single ⟨e₁ + e₃ + e₂, (), rfl⟩ (fun b _ hb => absurd (Subsingleton.elim _ _) hb)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [sum_lab, sum_lab, sum_sig, sum_lab, sum_lab, one_smul]
  all_goals ring

/-- **`Z_N × C_i`**: the cyclic group with the inversion. -/
noncomputable abbrev csysZi : CMSys (X := fun _ : ZMod N × ZMod 2 => ℂ) (Sys.parτ (chi N)) (Sys.LP (L N)) :=
  (csysZ N).par

/-- The 9-Γ of `Z_N × C_i` are `1`. -/
theorem nine_one_i (e₁ e₂ e₃ e₄ u : ZMod N × ZMod 2) {x z x' z' : ZMod N × ZMod 2} (r : Sys.LP (L N) e₁ e₂ x)
    (s : Sys.LP (L N) e₃ e₄ z) (t : Sys.LP (L N) x z u) (r' : Sys.LP (L N) e₁ e₃ x')
    (s' : Sys.LP (L N) e₂ e₄ z') (t' : Sys.LP (L N) x' z' u) (v : ℂ) :
    (nine (csysZi N).distinct ((csysZi N).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v = v := by
  rw [CMSys.par_nine]
  exact nine_one N _ _ _ _ _ _ _ _ _ _ _ v

end AbelPG
