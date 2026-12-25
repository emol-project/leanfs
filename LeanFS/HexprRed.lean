import LeanFS.HexprOps16
import LeanFS.HexprTower

/-!
# The reduced elements of the operators of one orbital (stage H2)

For the unitary couplings (`sysU`) and the physical states of one orbital (`physD DOrbN`, which for `⋀⁰, ⋀¹, ⋀²` are the
states `DOrb`: the vacuum, `a†_m`, `x ∧ y`) the reduced elements of an operator given by blocks are fixed by its values
on the top vectors:
* `cOrb_one` : `physD DOrbN` is `DOrb` on the three states.
* `redIs_orb` : if `B` has the shift `d` and `B (b_l ⊗ ·) (coup.b (top)) = β l • b_l' (top)` in the frames
  `l' = l + d`, then its reduced elements are `β l / μ` there and `0` elsewhere.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

lemma rorb_le {k x : ℕ} (r : ROrb k x) : k ≤ 2 ∧ chOrb k = x := by
  refine ⟨?_, r.2⟩
  rcases k with _ | _ | _ | k
  · omega
  · omega
  · omega
  · exact r.1.elim0

/-- The factor between the physical states of one orbital and `DOrb`. -/
noncomputable def cOrb (k x : ℕ) : ℝ := √(((x : ℝ) + 1) / 2 ^ k) * (√(νOrb k))⁻¹

lemma physOrb_b (k x : ℕ) (r : ROrb k x) (u : V x) :
    (physD DOrbN k).b x r u = ((cOrb k x : ℝ) : ℂ) • (DOrb k).b x r u := by
  rw [physD_b, DOrbN_b, smul_smul, ← Complex.ofReal_mul, cOrb]

/-- **The physical states of one orbital are `DOrb`**: the vacuum, `a†_m` and `x ∧ y`. -/
lemma cOrb_one {k : ℕ} (hk : k ≤ 2) : cOrb k (chOrb k) = 1 := by
  interval_cases k
  · simp [cOrb, chOrb, νOrb]
  · simp [cOrb, chOrb, νOrb]
  · have h : (0 : ℝ) < √(1 / 4) := Real.sqrt_pos.mpr (by norm_num)
    simp only [cOrb, chOrb, νOrb]
    rw [show (((0 : ℕ) : ℝ) + 1) / 2 ^ 2 = 1 / 4 by norm_num]
    exact mul_inv_cancel₀ h.ne'

variable {b : ℕ} {B : Blk (V b) (V 1)}

/-- **The reduced elements of an operator of one orbital from its values on the top vectors.** -/
theorem redIs_orb (hB : ∀ k k', Comm ((spin b).tprod (ext1 k)) (ext1 k') (B k k')) {d : ℤ} (hs : IsShift B d)
    (β : ℕ → ℝ)
    (H : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + d → ∀ (t : Lab b (chOrb l) (chOrb l')) (s : ROrb l (chOrb l))
      (r' : ROrb l' (chOrb l')),
      B l l' (((DOrb l).b (chOrb l) s).lTensor (V b) ((coup b (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
        ((β l : ℝ) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0)) :
    sysU.RedIs (physD DOrbN) hB
      (fun l l' _ _ x _ t => if (l' : ℤ) = l + d then β l * (mu b x t.1)⁻¹ else 0) := by
  intro l l' y r' x s t w
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  obtain ⟨ρ, hρ⟩ := sysU.real (rmat ((physD DOrbN l).rtree sysU.distinct fun x => sysU.coup b x) (physD DOrbN l')
    ⟨B l l', hB l l'⟩ (chOrb l') r' ⟨chOrb l, s, t⟩).2
  rw [hρ w]
  have h0 := hρ (mono (chOrb l') 0)
  change (physD DOrbN l').a (chOrb l') r' (B l l' (((physD DOrbN l).b (chOrb l) s).lTensor (V b)
    ((sysU.coup b (chOrb l)).b (chOrb l') t (mono (chOrb l') 0)))) = _ at h0
  have hm : mono (chOrb l') 0 ≠ 0 := (mono_li₁ (chOrb l')).ne_zero 0
  congr 1
  dsimp only
  by_cases hd : (l' : ℤ) = l + d
  · rw [ite_eq_left hd]
    have e1 : (physD DOrbN l).b (chOrb l) s = (DOrb l).b (chOrb l) s :=
      LinearMap.ext fun u => by rw [physOrb_b, cOrb_one hl, Complex.ofReal_one, one_smul]
    have e2 : ∀ u, (DOrb l').b (chOrb l') r' u = (physD DOrbN l').b (chOrb l') r' u := fun u => by
      rw [physOrb_b, cOrb_one hl', Complex.ofReal_one, one_smul]
    rw [e1, sysSU2.scale_b, LinearMap.smul_apply, map_smul, map_smul] at h0
    erw [H l l' hl hl' hd t s r'] at h0
    rw [e2, map_smul, map_smul, (physD DOrbN l').orth, ite_eq_left rfl, smul_smul, ← Complex.ofReal_mul] at h0
    have := smul_left_injective ℂ hm h0
    rw [Complex.ofReal_inj] at this
    rw [← this, mul_comm]
  · rw [ite_eq_right hd]
    rw [hs l l' hd, LinearMap.zero_apply, map_zero] at h0
    have h1 : (ρ : ℂ) • mono (chOrb l') 0 = (0 : ℂ) • mono (chOrb l') 0 := by rw [← h0, zero_smul]
    exact_mod_cast smul_left_injective ℂ hm h1

/-! ### The states and the simple couplings on the top vectors -/

lemma dorb0 (s : ROrb 0 0) : (DOrb 0).b 0 s = b0 := by rw [rorb_eq s (r0 0 Nat.one_pos)]; rfl
lemma dorb1 (s : ROrb 1 1) : (DOrb 1).b 1 s = b1 := by rw [rorb_eq s (r0 1 Nat.one_pos)]; rfl
lemma dorb2 (s : ROrb 2 0) : (DOrb 2).b 0 s = b2 := by rw [rorb_eq s (r0 2 Nat.one_pos)]; rfl

lemma kr_l0 {n : ℕ} (p : Lab 0 n n) : kf 0 n p.1 * racahV 0 n p.1 0 (0, 0) = 1 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [racahV_top (by omega) (by omega) _ (by simp [hp]), hp]
  simp [kf, fa]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [div_self h, mul_one]

lemma mu_l0 {n m : ℕ} (p : Lab 0 n m) : mu 0 n p.1 = 1 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [mu, hp]
  simp [kf, normK]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have e : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) / (n.factorial * n.factorial * ((n : ℝ) + 1)) = 1 := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [div_self h, one_mul, e, Real.sqrt_one]

/-! ### The identity -/

theorem red_I : sysU.RedIs (physD DOrbN) comm_Iop (fun l l' _ _ _ _ _ => if l' = l then 1 else 0) := by
  have H : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + 0 → ∀ (t : Lab 0 (chOrb l) (chOrb l')) (s : ROrb l (chOrb l))
      (r' : ROrb l' (chOrb l')),
      Iop l l' (((DOrb l).b (chOrb l) s).lTensor (V 0) ((coup 0 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
        (((fun _ => 1 : ℕ → ℝ) l : ℝ) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
    intro l l' hl hl' hd t s r'
    obtain rfl : l' = l := by omega
    rw [b_l0 t, map_smul, map_smul, LinearMap.lTensor_tmul, kr_l0 t, rorb_eq s r']
    simp [Iop, e0_mono, idBlk_same]
  intro l l' y r' x s t w
  rw [redIs_orb comm_Iop isShift_Iop (fun _ => 1) H l l' y r' x s t w]
  congr 2
  by_cases h : l' = l <;> simp [h, mu_l0 t]

/-! ### Creation and annihilation -/

lemma b0_mono : b0 (mono 0 0) = vac := by
  simp only [b0, LinearEquiv.coe_coe, LinearEquiv.trans_apply, e0_mono, zeroEquiv_symm_apply, one_smul]
  congr 1

lemma b1_val (v : V 1) : b1 v = s1 v := by
  simp only [b1, LinearEquiv.coe_coe, oneEquiv_symm_apply]
  congr 1
  funext i; fin_cases i; rfl

lemma kr_r0 {n : ℕ} (p : Lab n 0 n) : kf n 0 p.1 * racahV n 0 p.1 0 (0, 0) = 1 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [racahV_top (by omega) (by omega) _ (by simp [hp]), hp]
  simp [kf, fa]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [div_self h, mul_one]

lemma swap12 (u v : V 1) : ιMulti ℂ 2 ![v, u] = -ιMulti ℂ 2 ![u, v] := by
  have h := (ιMulti ℂ 2 (M := V 1)).map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma kf111 : kf 1 1 1 = 1 := by norm_num [kf, Nat.factorial]

/-- The values of creation on the top vectors: `1` and `2`. -/
lemma top_C : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + 1 → ∀ (t : Lab 1 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    Cb l l' (((DOrb l).b (chOrb l) s).lTensor (V 1) ((coup 1 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((fun l => if l = 0 then 1 else 2 : ℕ → ℝ) l : ℝ) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd t s r'
  obtain rfl : l' = l + 1 := by omega
  interval_cases l
  · revert t s r'
    change ∀ (s : ROrb 0 0) (t : Lab 1 0 1) (r' : ROrb 1 1),
      Cb 0 1 (((DOrb 0).b 0 s).lTensor (V 1) ((coup 1 0).b 1 t (mono 1 0))) =
        (((fun l => if l = 0 then 1 else 2 : ℕ → ℝ) 0 : ℝ) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro s t r'
    rw [b_r0 t, kr_r0 t, dorb0, dorb1, map_smul, map_smul, LinearMap.lTensor_tmul, b0_mono, c0, b1_val]
    simp
  · revert t s r'
    change ∀ (s : ROrb 1 1) (t : Lab 1 1 0) (r' : ROrb 2 0),
      Cb 1 2 (((DOrb 1).b 1 s).lTensor (V 1) ((coup 1 1).b 0 t (mono 0 0))) =
        (((fun l => if l = 0 then 1 else 2 : ℕ → ℝ) 1 : ℝ) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro s t r'
    rw [sysSU2.uniq t pS, b_S, kf111, dorb1, dorb2, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, b1_val, b1_val, c1, c1, b2_one, swap12]
    simp
    module
  · omega

/-- The values of the contraction on the top vectors: `1` and `-1/2`. -/
lemma top_A : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (-1) → ∀ (t : Lab 1 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    Ab l l' (((DOrb l).b (chOrb l) s).lTensor (V 1) ((coup 1 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((fun l => if l = 1 then 1 else -1 / 2 : ℕ → ℝ) l : ℝ) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd t s r'
  obtain rfl : l = l' + 1 := by omega
  interval_cases l'
  · revert t s r'
    change ∀ (r' : ROrb 0 0) (t : Lab 1 1 0) (s : ROrb 1 1),
      Ab 1 0 (((DOrb 1).b 1 s).lTensor (V 1) ((coup 1 1).b 0 t (mono 0 0))) =
        (((fun l => if l = 1 then 1 else -1 / 2 : ℕ → ℝ) 1 : ℝ) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro r' t s
    rw [sysSU2.uniq t pS, b_S, kf111, dorb1, dorb0, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, b1_val, b1_val, a0, a0, blv01, blv10, b0_mono]
    simp
    module
  · revert t s r'
    change ∀ (r' : ROrb 1 1) (t : Lab 1 0 1) (s : ROrb 2 0),
      Ab 2 1 (((DOrb 2).b 0 s).lTensor (V 1) ((coup 1 0).b 1 t (mono 1 0))) =
        (((fun l => if l = 1 then 1 else -1 / 2 : ℕ → ℝ) 2 : ℝ) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro r' t s
    rw [b_r0 t, kr_r0 t, dorb2, dorb1, map_smul, map_smul, LinearMap.lTensor_tmul, b2_one, a1, blv00, blv01, b1_val]
    simp
    congr 1
    norm_num
  · omega

lemma mu_r0 {n m : ℕ} (p : Lab n 0 m) : mu n 0 p.1 = 1 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [mu, hp]
  simp [kf, normK]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have e : (n.factorial : ℝ) * ((n + 1).factorial : ℝ) / (n.factorial * n.factorial * ((n : ℝ) + 1)) = 1 := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [div_self h, one_mul, e, Real.sqrt_one]

lemma mu_S (p : Lab 1 1 0) : mu 1 1 p.1 = √2 := by
  rw [sysSU2.uniq p pS, mu, show ((pS.1 : ℕ)) = 1 from rfl]
  norm_num [kf, normK, Nat.factorial]

lemma mu100 : mu 1 0 0 = 1 := by norm_num [mu, kf, normK, Nat.factorial]

lemma two_inv_mu (t : Lab 1 1 0) : 2 * (mu 1 1 t.1)⁻¹ = √2 := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [mu_S]
  field_simp
  linarith

theorem red_C : sysU.RedIs (physD DOrbN) hCb
    (fun l l' _ _ _ _ _ => if l = 0 ∧ l' = 1 then 1 else if l = 1 ∧ l' = 2 then √2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCb sCb _ top_C l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb]
  · exact mu100
  · exact two_inv_mu t

theorem red_A : sysU.RedIs (physD DOrbN) hAb
    (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 0 then √2 / 2 else if l = 2 ∧ l' = 1 then -1 / 2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hAb sAb _ top_A l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb]
  · have := two_inv_mu t
    linarith
  · exact mu100

/-! ### The couplings on all vectors -/

/-- **The coupling on every vector of the basis** (`emb_racah`). -/
lemma b_vk {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) (q : Fin (N + 1)) : (coup n₁ n₂).b N p (vk N q) = ((kf n₁ n₂ p.1 : ℚ) : ℂ) •
    ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1), ((racahV n₁ n₂ p.1 q (a, b) * (n₁.choose a * n₂.choose b) : ℚ) : ℂ) •
      (mono n₁ a ⊗ₜ mono n₂ b) := by
  obtain ⟨p, rfl⟩ := p
  have hp := p.2
  have h := emb_racah (n₁ := n₁) (n₂ := n₂) (p := p) (by omega) (by omega) q
  refine h.trans ?_
  rw [kf]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [vk, vk, TensorProduct.smul_tmul_smul, smul_smul]

lemma b_T1 : (coup 1 1).b 2 pT (mono 2 1) = mono 1 0 ⊗ₜ mono 1 1 + mono 1 1 ⊗ₜ mono 1 0 := by
  have h := b_vk pT 1
  have e1 : racahV 1 1 0 1 (0, 0) = 0 := by decide +kernel
  have e2 : racahV 1 1 0 1 (0, 1) = 1 := by decide +kernel
  have e3 : racahV 1 1 0 1 (1, 0) = 1 := by decide +kernel
  have e4 : racahV 1 1 0 1 (1, 1) = 0 := by decide +kernel
  have ek : kf 1 1 0 = 2 := by norm_num [kf, Nat.factorial]
  rw [show ((pT.1 : ℕ)) = 0 from rfl, ek, vk, map_smul] at h
  simp [Fin.sum_univ_succ, e1, e2, e3, e4] at h
  rw [← smul_add] at h
  exact smul_right_injective _ (by norm_num) h

lemma b_21 (t : Lab 2 1 1) : (coup 2 1).b 1 t (mono 1 0) =
    mono 2 0 ⊗ₜ mono 1 1 + (-1 : ℂ) • (mono 2 1 ⊗ₜ mono 1 0) := by
  rw [sysSU2.uniq t pT11, b_top]
  have e1 : racahV 2 1 1 0 (0, 0) = 0 := by decide +kernel
  have e2 : racahV 2 1 1 0 (0, 1) = 2 := by decide +kernel
  have e3 : racahV 2 1 1 0 (1, 0) = -1 := by decide +kernel
  have e4 : racahV 2 1 1 0 (1, 1) = 0 := by decide +kernel
  have e5 : racahV 2 1 1 0 (2, 0) = 0 := by decide +kernel
  have e6 : racahV 2 1 1 0 (2, 1) = 0 := by decide +kernel
  have ek : kf 2 1 1 = 1 / 2 := by norm_num [kf, Nat.factorial]
  rw [show ((pT11.1 : ℕ)) = 1 from rfl, ek]
  simp [Fin.sum_univ_succ, e1, e2, e3, e4, e5, e6]
  module

lemma b_01 (t : Lab 0 1 1) : (coup 0 1).b 1 t (mono 1 1) = mono 0 0 ⊗ₜ mono 1 1 := by
  have h := b_vk t 1
  have hp : (t.1 : ℕ) = 0 := by have := lab_le t; omega
  have e1 : racahV 0 1 0 1 (0, 0) = 0 := by decide +kernel
  have e2 : racahV 0 1 0 1 (0, 1) = 1 := by decide +kernel
  have ek : kf 0 1 0 = 1 := by norm_num [kf, Nat.factorial]
  rw [hp, ek, vk] at h
  simp [Fin.sum_univ_succ, e1, e2] at h
  exact h

/-! ### The values of the coupled products -/

lemma cas1 : CAS 1 1 (mono 0 0 ⊗ₜ s1 (mono 1 0)) = (-1 / 2 : ℂ) • s1 (mono 1 0) := by
  rw [CAS, cpl_tmul, b_S, kf111, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul, compBlk_tmul,
    compBlk_tmul]
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ Ab 1 0 (mono 1 1 ⊗ₜ s1 (mono 1 0))) +
    _ • Cb 0 1 (mono 1 1 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 0))) = _
  rw [a0, a0, c0s, c0s, blv10, blv00]
  simp

lemma cas2 : CAS 2 2 (mono 0 0 ⊗ₜ e12) = (-1 : ℂ) • e12 := by
  rw [CAS, cpl_tmul, b_S, kf111, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul, compBlk_tmul,
    compBlk_tmul]
  change _ • Cb 1 2 (mono 1 0 ⊗ₜ Ab 2 1 (mono 1 1 ⊗ₜ e12)) + _ • Cb 1 2 (mono 1 1 ⊗ₜ Ab 2 1 (mono 1 0 ⊗ₜ e12)) = _
  rw [e12, a1, a1, blv10, bl11, blv00, blv01]
  simp only [tmul_add, tmul_smul, map_add, map_smul, c1, swap12 (mono 1 0) (mono 1 1)]
  simp
  module

lemma kf110 : kf 1 1 0 = 2 := by norm_num [kf, Nat.factorial]

lemma cat_a : CAT 1 1 (mono 2 0 ⊗ₜ s1 (mono 1 1)) = s1 (mono 1 0) := by
  rw [CAT, cpl_tmul, b_T, kf110, ← smul_tmul', map_smul, compBlk_tmul]
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 1))) = _
  rw [a0, c0s, blv01, smul_smul]
  norm_num

lemma cat_b : CAT 1 1 (mono 2 1 ⊗ₜ s1 (mono 1 0)) = (-1 / 2 : ℂ) • s1 (mono 1 0) := by
  rw [CAT, cpl_tmul, b_T1, add_tmul, map_add, compBlk_tmul, compBlk_tmul]
  change Cb 0 1 (mono 1 0 ⊗ₜ Ab 1 0 (mono 1 1 ⊗ₜ s1 (mono 1 0))) +
    Cb 0 1 (mono 1 1 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 0))) = _
  rw [a0, a0, c0s, c0s, blv10, blv00]
  simp

lemma ccs0 : CCS 0 2 (mono 0 0 ⊗ₜ vac) = (2 : ℂ) • e12 := by
  rw [ccs_val, kf111, swap12 (mono 1 0) (mono 1 1), e12]
  simp
  module

lemma cca_xy : CCA 1 2 (mono 1 0 ⊗ₜ s1 (mono 1 1)) = e12 := by
  rw [CCA, cpl_tmul, b_l0, kr_l0, ← smul_tmul', map_smul, compBlk_tmul]
  change _ • CCS 0 2 (mono 0 0 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 1))) = _
  rw [a0, blv01, TensorProduct.tmul_smul, map_smul, ccs0]
  simp

lemma cca_yx : CCA 1 2 (mono 1 1 ⊗ₜ s1 (mono 1 0)) = (-1 : ℂ) • e12 := by
  rw [CCA, cpl_tmul, b_01, compBlk_tmul]
  change CCS 0 2 (mono 0 0 ⊗ₜ Ab 1 0 (mono 1 1 ⊗ₜ s1 (mono 1 0))) = _
  rw [a0, blv10, TensorProduct.tmul_smul, map_smul, ccs0]
  rw [smul_smul]
  congr 1
  norm_num

lemma caa2 : CAA 2 1 (mono 1 0 ⊗ₜ e12) = (-1 / 2 : ℂ) • s1 (mono 1 0) := by
  rw [CAA, cpl_tmul, b_r0, kr_r0, ← smul_tmul', map_smul, compBlk_tmul]
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ AAS 2 0 (mono 0 0 ⊗ₜ e12)) = _
  rw [aas_val, c0s, cAAS, kf111]
  simp

lemma ccaa2 : CCAA 2 2 (mono 0 0 ⊗ₜ e12) = (-1 : ℂ) • e12 := by
  rw [CCAA, cpl_tmul, b_l0, kr_l0, ← smul_tmul', map_smul, compBlk_tmul]
  change _ • CCS 0 2 (mono 0 0 ⊗ₜ AAS 2 0 (mono 0 0 ⊗ₜ e12)) = _
  rw [aas_val, TensorProduct.tmul_smul, map_smul, ccs0, cAAS, kf111]
  simp
  module

lemma b2_e : b2 (mono 0 0) = e12 := b2_one

/-! ### The top vectors of the coupled products -/

noncomputable def βCAS (l : ℕ) : ℝ := if l = 1 then -1 / 2 else if l = 2 then -1 else 0

lemma top_CAS : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (0) → ∀ (t : Lab 0 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CAS l l' (((DOrb l).b (chOrb l) s).lTensor (V 0) ((coup 0 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCAS l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l' = l := by omega
  interval_cases l'
  · show ∀ (t : Lab 0 0 0) (s : ROrb 0 0) (r' : ROrb 0 0),
      CAS 0 0 (((DOrb 0).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βCAS 0 : ℝ)) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro t s r'
    have z : CAS 0 0 = 0 := cpl_zero Cb sAb pS (k := 0) (by norm_num) 0
    rw [z, LinearMap.zero_apply]
    simp [βCAS]
  · show ∀ (t : Lab 0 1 1) (s : ROrb 1 1) (r' : ROrb 1 1),
      CAS 1 1 (((DOrb 1).b 1 s).lTensor (V 0) ((coup 0 1).b 1 t (mono 1 0))) =
        (((βCAS 1 : ℝ)) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro t s r'
    rw [b_l0 t, kr_l0 t, dorb1, dorb1, map_smul, map_smul, LinearMap.lTensor_tmul, b1_val, cas1]
    simp [βCAS]
  · show ∀ (t : Lab 0 0 0) (s : ROrb 2 0) (r' : ROrb 2 0),
      CAS 2 2 (((DOrb 2).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βCAS 2 : ℝ)) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro t s r'
    rw [b_l0 t, kr_l0 t, dorb2, dorb2, map_smul, map_smul, LinearMap.lTensor_tmul, b2_e, cas2]
    simp [βCAS]

noncomputable def βCAT (_l : ℕ) : ℝ := 3 / 2

lemma top_CAT : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (0) → ∀ (t : Lab 2 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CAT l l' (((DOrb l).b (chOrb l) s).lTensor (V 2) ((coup 2 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCAT l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l' = l := by omega
  interval_cases l'
  · show ∀ (t : Lab 2 0 0) (s : ROrb 0 0) (r' : ROrb 0 0),
      CAT 0 0 (((DOrb 0).b 0 s).lTensor (V 2) ((coup 2 0).b 0 t (mono 0 0))) =
        (((βCAT 0 : ℝ)) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro t
    have := lab_le t
    omega
  · show ∀ (t : Lab 2 1 1) (s : ROrb 1 1) (r' : ROrb 1 1),
      CAT 1 1 (((DOrb 1).b 1 s).lTensor (V 2) ((coup 2 1).b 1 t (mono 1 0))) =
        (((βCAT 1 : ℝ)) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro t s r'
    rw [b_21 t, dorb1, dorb1, map_add, map_add, map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, b1_val, b1_val, cat_a, cat_b]
    simp [βCAT]
    module
  · show ∀ (t : Lab 2 0 0) (s : ROrb 2 0) (r' : ROrb 2 0),
      CAT 2 2 (((DOrb 2).b 0 s).lTensor (V 2) ((coup 2 0).b 0 t (mono 0 0))) =
        (((βCAT 2 : ℝ)) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro t
    have := lab_le t
    omega

noncomputable def βCCS (_l : ℕ) : ℝ := 2

lemma top_CCS : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (2) → ∀ (t : Lab 0 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CCS l l' (((DOrb l).b (chOrb l) s).lTensor (V 0) ((coup 0 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCCS l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l' = l + 2 := by omega
  interval_cases l
  · show ∀ (t : Lab 0 0 0) (s : ROrb 0 0) (r' : ROrb 2 0),
      CCS 0 2 (((DOrb 0).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βCCS 0 : ℝ)) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro t s r'
    rw [b_l0 t, kr_l0 t, dorb0, dorb2, map_smul, map_smul, LinearMap.lTensor_tmul, b0_mono, ccs0, b2_e]
    simp [βCCS]
  · omega
  · omega

noncomputable def βAAS (_l : ℕ) : ℝ := -1 / 2

lemma top_AAS : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (-2) → ∀ (t : Lab 0 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    AAS l l' (((DOrb l).b (chOrb l) s).lTensor (V 0) ((coup 0 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βAAS l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l = l' + 2 := by omega
  interval_cases l'
  · show ∀ (t : Lab 0 0 0) (s : ROrb 2 0) (r' : ROrb 0 0),
      AAS 2 0 (((DOrb 2).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βAAS 2 : ℝ)) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro t s r'
    rw [b_l0 t, kr_l0 t, dorb2, dorb0, map_smul, map_smul, LinearMap.lTensor_tmul, b2_e, aas_val, b0_mono, cAAS, kf111]
    simp [βAAS]
  · omega
  · omega

noncomputable def βCCA (l : ℕ) : ℝ := if l = 1 then 2 else 0

lemma top_CCA : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (1) → ∀ (t : Lab 1 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CCA l l' (((DOrb l).b (chOrb l) s).lTensor (V 1) ((coup 1 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCCA l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l' = l + 1 := by omega
  interval_cases l
  · show ∀ (t : Lab 1 0 1) (s : ROrb 0 0) (r' : ROrb 1 1),
      CCA 0 1 (((DOrb 0).b 0 s).lTensor (V 1) ((coup 1 0).b 1 t (mono 1 0))) =
        (((βCCA 0 : ℝ)) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro t s r'
    have z : CCA 0 1 = 0 := cpl_zero CCS sAb p01 (k := 0) (by norm_num) 1
    rw [z, LinearMap.zero_apply]
    simp [βCCA]
  · show ∀ (t : Lab 1 1 0) (s : ROrb 1 1) (r' : ROrb 2 0),
      CCA 1 2 (((DOrb 1).b 1 s).lTensor (V 1) ((coup 1 1).b 0 t (mono 0 0))) =
        (((βCCA 1 : ℝ)) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro t s r'
    rw [sysSU2.uniq t pS, b_S, kf111, dorb1, dorb2, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, b1_val, b1_val, cca_xy, cca_yx, b2_e]
    simp [βCCA]
    module
  · omega

noncomputable def βCAA (l : ℕ) : ℝ := if l = 2 then -1 / 2 else 0

lemma top_CAA : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (-1) → ∀ (t : Lab 1 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CAA l l' (((DOrb l).b (chOrb l) s).lTensor (V 1) ((coup 1 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCAA l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l = l' + 1 := by omega
  interval_cases l'
  · show ∀ (t : Lab 1 1 0) (s : ROrb 1 1) (r' : ROrb 0 0),
      CAA 1 0 (((DOrb 1).b 1 s).lTensor (V 1) ((coup 1 1).b 0 t (mono 0 0))) =
        (((βCAA 1 : ℝ)) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro t s r'
    have z : CAA 1 0 = 0 := cpl_zero Cb sAAS p10 (k := 1) (by norm_num) 0
    rw [z, LinearMap.zero_apply]
    simp [βCAA]
  · show ∀ (t : Lab 1 0 1) (s : ROrb 2 0) (r' : ROrb 1 1),
      CAA 2 1 (((DOrb 2).b 0 s).lTensor (V 1) ((coup 1 0).b 1 t (mono 1 0))) =
        (((βCAA 2 : ℝ)) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro t s r'
    rw [b_r0 t, kr_r0 t, dorb2, dorb1, map_smul, map_smul, LinearMap.lTensor_tmul, b2_e, caa2, b1_val]
    simp [βCAA]
  · omega

noncomputable def βCCAA (l : ℕ) : ℝ := if l = 2 then -1 else 0

lemma top_CCAA : ∀ l l' : ℕ, l ≤ 2 → l' ≤ 2 → (l' : ℤ) = l + (0) → ∀ (t : Lab 0 (chOrb l) (chOrb l'))
    (s : ROrb l (chOrb l)) (r' : ROrb l' (chOrb l')),
    CCAA l l' (((DOrb l).b (chOrb l) s).lTensor (V 0) ((coup 0 (chOrb l)).b (chOrb l') t (mono (chOrb l') 0))) =
      (((βCCAA l : ℝ)) : ℂ) • (DOrb l').b (chOrb l') r' (mono (chOrb l') 0) := by
  intro l l' hl hl' hd
  obtain rfl : l' = l := by omega
  interval_cases l'
  · show ∀ (t : Lab 0 0 0) (s : ROrb 0 0) (r' : ROrb 0 0),
      CCAA 0 0 (((DOrb 0).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βCCAA 0 : ℝ)) : ℂ) • (DOrb 0).b 0 r' (mono 0 0)
    intro t s r'
    have z : CCAA 0 0 = 0 := cpl_zero CCS sAAS p00 (k := 0) (by norm_num) 0
    rw [z, LinearMap.zero_apply]
    simp [βCCAA]
  · show ∀ (t : Lab 0 1 1) (s : ROrb 1 1) (r' : ROrb 1 1),
      CCAA 1 1 (((DOrb 1).b 1 s).lTensor (V 0) ((coup 0 1).b 1 t (mono 1 0))) =
        (((βCCAA 1 : ℝ)) : ℂ) • (DOrb 1).b 1 r' (mono 1 0)
    intro t s r'
    have z : CCAA 1 1 = 0 := cpl_zero CCS sAAS p00 (k := 1) (by norm_num) 1
    rw [z, LinearMap.zero_apply]
    simp [βCCAA]
  · show ∀ (t : Lab 0 0 0) (s : ROrb 2 0) (r' : ROrb 2 0),
      CCAA 2 2 (((DOrb 2).b 0 s).lTensor (V 0) ((coup 0 0).b 0 t (mono 0 0))) =
        (((βCCAA 2 : ℝ)) : ℂ) • (DOrb 2).b 0 r' (mono 0 0)
    intro t s r'
    rw [b_l0 t, kr_l0 t, dorb2, dorb2, map_smul, map_smul, LinearMap.lTensor_tmul, b2_e, ccaa2]
    simp [βCCAA]

/-! ### The reduced elements of the coupled products -/

lemma mu000 : mu 0 0 0 = 1 := by norm_num [mu, kf, normK, Nat.factorial]
lemma mu010 : mu 0 1 0 = 1 := by norm_num [mu, kf, normK, Nat.factorial]

lemma three_mu (t : Lab 2 1 1) : 3 / 2 * (mu 2 1 t.1)⁻¹ = √6 / 2 := by
  have h : √6 * √6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  have e : mu 2 1 t.1 = √6 / 2 := by
    rw [sysSU2.uniq t pT11, mu, show ((pT11.1 : ℕ)) = 1 from rfl]
    norm_num [kf, normK, Nat.factorial]
    ring
  rw [e]
  field_simp
  linarith

theorem red_CAS : sysU.RedIs (physD DOrbN) hCAS (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 1 then -1 / 2 else if l = 2 ∧ l' = 2 then -1 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCAS sCAS _ top_CAS l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCAS, mu000, mu010]

theorem red_CAT : sysU.RedIs (physD DOrbN) hCAT (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 1 then √6 / 2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCAT sCAT _ top_CAT l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCAT]
  · exfalso; have := lab_le (show Lab 2 0 0 from t); omega
  · exact three_mu t
  · exfalso; have := lab_le (show Lab 2 0 0 from t); omega

theorem red_CCS : sysU.RedIs (physD DOrbN) hCCS (fun l l' _ _ _ _ _ => if l = 0 ∧ l' = 2 then 2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCCS sCCS _ top_CCS l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCCS, mu000]

theorem red_AAS : sysU.RedIs (physD DOrbN) hAAS (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 0 then -1 / 2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hAAS sAAS _ top_AAS l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βAAS, mu000]

theorem red_CCA : sysU.RedIs (physD DOrbN) hCCA (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 2 then √2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCCA sCCA _ top_CCA l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCCA, mu100]
  exact two_inv_mu t

theorem red_CAA : sysU.RedIs (physD DOrbN) hCAA (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 1 then -1 / 2 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCAA sCAA _ top_CAA l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCAA, mu100]

theorem red_CCAA : sysU.RedIs (physD DOrbN) hCCAA (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 2 then -1 else 0) := by
  intro l l' y r' x s t w
  rw [redIs_orb hCCAA sCCAA _ top_CCAA l l' y r' x s t w]
  congr 2
  obtain ⟨hl, rfl⟩ := rorb_le s
  obtain ⟨hl', rfl⟩ := rorb_le r'
  dsimp only
  interval_cases l <;> interval_cases l' <;> simp [chOrb, βCCAA, mu000, mu010]

end Hexpr
