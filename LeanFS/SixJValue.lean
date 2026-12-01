import LeanFS.Hop

/-!
# The recoupling numbers of SU(2), as finite sums

`X_L` and `X_R` of `Transfer` for spins, in doubled angular momenta, by Racah's vectors (`racahV`):
* `recL_value`, `recR_value` : `κ = xL`, `κ = xR`, finite sums of rationals.
They are the 6j symbols (proved in `SixJClosed`: `xL_sixj`, `xR_sixj`; checked numerically in
`check_6j.py`),
`X_L = (-1)^((e+x+y+z)/2) √((x'+1)(z₀+1)) {e x x'; y z z₀} μ(x,y;z₀) μ(e,z₀;z) / (μ(x',y;z) μ(e,x;x'))`, `μ² =
kf² normK`.
-/

open TensorProduct exteriorPower Corep
open Su2Coupling (racahV normK Idx)

namespace Su2Corep

/-- `kf · normK`. -/
def kn (n₁ n₂ p : ℕ) : ℚ := kf n₁ n₂ p * normK n₁ n₂ p

lemma kn_ne (n₁ n₂ p : ℕ) : kn n₁ n₂ p ≠ 0 := by unfold kn kf normK; positivity

/-- A component of a coupling, by Racah's vectors. -/
lemma co_a {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (w : V n₁) (b : Fin (n₂ + 1)) :
    co q ((coup n₁ n₂).a N p (w ⊗ₜ mono n₂ b)) = ∑ c : Fin (n₁ + 1), co c w *
        ((racahV n₁ n₂ p.1 q (c, b) / kn n₁ n₂ p.1 : ℚ) : ℂ) := by
  conv_lhs => rw [mono_expand w]
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, co_coup p hq, kn,
    smul_eq_mul]
  rfl

lemma co_a' {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (a : Fin (n₁ + 1)) (w : V n₂) :
    co q ((coup n₁ n₂).a N p (mono n₁ a ⊗ₜ w)) = ∑ c : Fin (n₂ + 1), co c w *
        ((racahV n₁ n₂ p.1 q (a, c) / kn n₁ n₂ p.1 : ℚ) : ℂ) := by
  conv_lhs => rw [mono_expand w]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, co_coup p hq, kn,
    smul_eq_mul]
  rfl

/-- The lowest component of `b u`, `u` the highest vector. -/
lemma b_top {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) : (coup n₁ n₂).b N p (mono N 0) = ((kf n₁ n₂ p.1 : ℚ) : ℂ) •
    ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1), ((racahV n₁ n₂ p.1 0 (a, b) * (n₁.choose a * n₂.choose b) : ℚ) : ℂ) •
      (mono n₁ a ⊗ₜ mono n₂ b) := by
  obtain ⟨p, rfl⟩ := p
  have hp := p.2
  have h := emb_racah (n₁ := n₁) (n₂ := n₂) (p := p) (by omega) (by omega) 0
  rw [vk, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_smul] at h
  refine h.trans ?_
  rw [kf]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [vk, vk, TensorProduct.smul_tmul_smul, smul_smul]

/-- The top component of the coupling of `e, z₀`: not zero. -/
lemma den_ne {e z₀ z : ℕ} (p : Lab e z₀ z) : racahV e z₀ p.1 0 (⟨p.1, by have := p.1.2; omega⟩, 0) ≠ 0 := by
  have h := p.1.2
  rw [sum_top e z₀ p.1 (by omega) (by omega)]
  have := Nat.factorial_ne_zero z₀
  have := Nat.factorial_ne_zero (z₀ - p.1)
  positivity

/-- The value of `X_L`. -/
def xL {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) : ℚ :=
  (∑ a : Fin (x + 1), ∑ b : Fin (y + 1), ∑ c : Fin (x' + 1), kf x y p₀.1 * racahV x y p₀.1 0 (a, b) *
      (x.choose a * y.choose b) *
    (racahV e x p₁.1 c (⟨p.1, by have := p.1.2; omega⟩, a) / kn e x p₁.1) * (racahV x' y q.1 0 (c, b) / kn x' y q.1)) /
  (racahV e z₀ p.1 0 (⟨p.1, by have := p.1.2; omega⟩, 0) / kn e z₀ p.1)

/-- The value of `X_R`. -/
def xR {e x y y' z₀ z : ℕ} (p₁ : Lab e y y') (q : Lab x y' z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) : ℚ :=
  (∑ a : Fin (x + 1), ∑ b : Fin (y + 1), ∑ c : Fin (y' + 1), kf x y p₀.1 * racahV x y p₀.1 0 (a, b) *
      (x.choose a * y.choose b) *
    (racahV e y p₁.1 c (⟨p.1, by have := p.1.2; omega⟩, b) / kn e y p₁.1) * (racahV x y' q.1 0 (a, c) / kn x y' q.1)) /
  (racahV e z₀ p.1 0 (⟨p.1, by have := p.1.2; omega⟩, 0) / kn e z₀ p.1)

/-- **`X_L` of spins.** -/
theorem recL_value {e x y x' z₀ z : ℕ} {p₁ : Lab e x x'} {q : Lab x' y z} {p₀ : Lab x y z₀} {p : Lab e z₀ z} {κ : ℝ}
    (h : sysSU2.IsRecL p₁ q p₀ p κ) : κ = xL p₁ q p₀ p := by
  have hP : (p.1 : ℕ) < e + 1 := by have := p.1.2; omega
  have e1 := congrArg (co 0) (h (mono e ⟨p.1, hP⟩) (mono z₀ 0))
  change co 0 ((coup x' y).a z q ((((coup e x).a x' p₁ ∘ₗ TensorProduct.mk ℂ _ _ _).rTensor _)
      ((coup x y).b z₀ p₀ (mono z₀ 0))))
    = co 0 ((κ : ℂ) • (coup e z₀).a z p _) at e1
  rw [map_smul, co_coup p (Nat.zero_le _), b_top] at e1
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    co_a q (Nat.zero_le _), smul_eq_mul] at e1
  simp only [co_coup p₁ (Nat.lt_succ_iff.mp (Fin.is_lt _))] at e1
  have hd : ((racahV e z₀ p.1 0 (⟨p.1, hP⟩, 0) / kn e z₀ p.1 : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (den_ne p) (kn_ne _ _ _)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_ratCast, xL, Rat.cast_div, eq_div_iff hd]
  simp only [kn] at e1 ⊢
  push_cast at e1 ⊢
  refine e1.symm.trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **`X_R` of spins.** -/
theorem recR_value {e x y y' z₀ z : ℕ} {p₁ : Lab e y y'} {q : Lab x y' z} {p₀ : Lab x y z₀} {p : Lab e z₀ z} {κ : ℝ}
    (h : sysSU2.IsRecR p₁ q p₀ p κ) : κ = xR p₁ q p₀ p := by
  have hP : (p.1 : ℕ) < e + 1 := by have := p.1.2; omega
  have e1 := congrArg (co 0) (h (mono e ⟨p.1, hP⟩) (mono z₀ 0))
  change co 0 ((coup x y').a z q ((((coup e y).a y' p₁ ∘ₗ TensorProduct.mk ℂ _ _ _).lTensor _)
      ((coup x y).b z₀ p₀ (mono z₀ 0))))
    = co 0 ((κ : ℂ) • (coup e z₀).a z p _) at e1
  rw [map_smul, co_coup p (Nat.zero_le _), b_top] at e1
  simp only [map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    co_a' q (Nat.zero_le _), smul_eq_mul] at e1
  simp only [co_coup p₁ (Nat.lt_succ_iff.mp (Fin.is_lt _))] at e1
  have hd : ((racahV e z₀ p.1 0 (⟨p.1, hP⟩, 0) / kn e z₀ p.1 : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (den_ne p) (kn_ne _ _ _)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_ratCast, xR, Rat.cast_div, eq_div_iff hd]
  simp only [kn] at e1 ⊢
  push_cast at e1 ⊢
  refine e1.symm.trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem isRecL {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    sysSU2.IsRecL p₁ q p₀ p (xL p₁ q p₀ p) := by
  obtain ⟨κ, h⟩ := sysSU2.exists_recL p₁ q p₀ p
  exact recL_value h ▸ h

theorem isRecR {e x y y' z₀ z : ℕ} (p₁ : Lab e y y') (q : Lab x y' z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    sysSU2.IsRecR p₁ q p₀ p (xR p₁ q p₀ p) := by
  obtain ⟨κ, h⟩ := sysSU2.exists_recR p₁ q p₀ p
  exact recR_value h ▸ h

open Sys (LP) in
/-- **One electron between two shells `nκ`, `n'κ` with parity and time reversal, with all numbers explicit**: the
cfp `c`, `c'` of each shell (any orthonormal convention), `ν = nuJ`, the recoupling numbers `xL`, `xR`.
The same with 6j symbols: `HopSixJ.hop_nk_sixj`. -/
theorem hop_nk (κ : ℤ) {RE RF : ℕ → ℕ × ZMod 2 → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
    [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
    {DE : ∀ k, Decomp (extCor gradP (Sys.parτ spin (nk κ)) k) (Sys.parτ spin) (RE k)}
    {DF : ∀ l, Decomp (extCor gradP (Sys.parτ spin (nk κ)) l) (Sys.parτ spin) (RF l)}
    (hE : ∀ k, sysJP.IsGram (co 0) (extForm (bl (nk κ).1) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysJP.IsGram (co 0) (extForm (bl (nk κ).1) l) (DF l) fun _ => 1)
    {N : ∀ x y J, Matrix (LP Lab x y J) (LP Lab x y J) ℝ}
    (hN : ∀ x y, sysJP.IsGram (co 0) (tForm (sysJP.bil (co 0) x) (sysJP.bil (co 0) y)) (sysJP.coup x y) (N x y))
    {n : ℕ} (i : Occ n) {x x' y y' z : ℕ × ZMod 2} (r : RE i.1.1 x) (r' : RE (i.1.1 + 1) x') (s : RF i.1.2 y)
    (s' : RF (i.1.2 + 1) y') (q : LP Lab x' y z) (q' : LP Lab x y' z) {p₁ : LP Lab (nk κ) x x'}
        {p₂ : LP Lab (nk κ) y y'}
    {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ} {c' : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ}
    (hc : sysJP.IsCfp (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c) (hc' : sysJP.IsCfp (DF i.1.2) (DF (i.1.2 + 1)) y y' p₂ c')
    (b : ℝ) (w : V z.1) :
    (sysJP.ncsf N DE DF (fun _ _ _ => sysSU2.par_nuPos unit_SU2 (nuPos _) _ _ _ (hN _ _) _ _) (n + 1)).a z
      ⟨Sys.succL i, x', r', y, s, q⟩ (oneBody n ((b : ℂ) • LinearMap.inl ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        ((sysJP.ncsf N DE DF (fun _ _ _ => sysSU2.par_nuPos unit_SU2 (nuPos _) _ _ _ (hN _ _) _ _) (n + 1)).b z
          ⟨Sys.succR i, x, r, y', s', q'⟩ w))
      = ((b * (-1) ^ i.1.1 * c r' r * c' s' s * √(nuJ q.1) * √(nuJ q'.1) *
          ∑ j : Σ z₀, LP Lab x y z₀, ∑ p : LP Lab (nk κ) j.1 z, (xL p₁.1 q.1 j.2.1 p.1 : ℝ) *
              (xR p₂.1 q'.1 j.2.1 p.1 : ℝ) /
            (nuJ j.2.1 * nuJ p.1) : ℝ) : ℂ) • w := by
  have hn : ∀ {a b d} (p : LP Lab a b d), N a b d p p = nuJ p.1 := fun {a b d} p => by
    obtain ⟨N', hN'⟩ := sysSU2.exists_gram unit_SU2 (tForm_inv (sysSU2.bil_inv unit_SU2 a.1)
      (sysSU2.bil_inv unit_SU2 b.1)) (sysSU2.coup a.1 b.1)
    obtain ⟨u, w, hne⟩ : ∃ u w, sysSU2.bil (co 0) d.1 u w ≠ 0 := by
      by_contra! h
      exact sysSU2.form_ne d.1 fun x w => unit_SU2.2 _ (h x w)
    have e2 := mul_right_cancel₀ hne ((hN a b).1 d p p u w |>.symm.trans (hN'.1 d.1 p.1 p.1 u w))
    rw [← nu_SU2 hN' p.1]
    exact_mod_cast e2
  have hp : ∀ x, sysJP.NuPos (co 0) x := fun x => sysSU2.par_nuPos unit_SU2 (nuPos x.1) x.2
  refine (sysJP.hop _ (sysSU2.par_unit₀ unit_SU2) hp hE hF hN i r r' s s' q q'
    hc hc' (fun z₀ p₀ p => (xL p₁.1 q.1 p₀.1 p.1 : ℝ)) (fun z₀ p₀ p => (xR p₂.1 q'.1 p₀.1 p.1 : ℝ))
    (fun z₀ p₀ p => isRecL p₁.1 q.1 p₀.1 p.1) (fun z₀ p₀ p => isRecR p₂.1 q'.1 p₀.1 p.1) b w).trans ?_
  simp only [hn]

end Su2Corep
