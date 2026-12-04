import LeanFS.SlString

/-!
# `g₂` and `so(7, B)` are simple (stage 237, step C4c-2)

In the basis of `G2Phi`: **`g2_simple`**: a subspace `I ⊆ g₂` with `[g₂, I] ⊆ I` is `0` or `g₂`;
**`soB_simple`**: the same for `so(7, B)`. With `finrank_g2 = 14` and `finrank_soB = 21` these are the simple Lie
algebras of Racah's chain `so(7) ⊃ g₂ ⊃ so(3)` (over `ℚ`, in the split form given by `B`).

The proof uses only the `so(3)`-structure: an ideal is stable under `ad L` and the Casimir, so it is the sum of its
intersections with `V₁`, `V₃`, `V₅` (`ideal_parts`, `ideal_parts3`: Lagrange interpolation in the Casimir
eigenvalues `4, 24, 60`); each intersection is `0` or everything (`V1_irr`, `V3_irr`, `V5_irr`); and the brackets
`[Y₀, L₋] = -Y₁`, `[Z₀, L₋] = -Z₁`, `[Y₀, Y₁₀] = -15L_z - 3Y₅`, `14[Z₀, Z₆] = -9L_z + Y₅ - 14Z₃` (`Y0_Y10`, `Z0_Z6`)
join the parts.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `I` is an ideal of the subspace `K` of `gl(7)`. -/
def IsIdealIn (I K : Submodule ℚ M7) : Prop := I ≤ K ∧ ∀ X ∈ K, ∀ Y ∈ I, X * Y - Y * X ∈ I

theorem Y0_Y10 : adZ (Yv 0) (Yv 10) = (-15 : ℤ) • Lz - (3 : ℤ) • Yv 5 := by decide +kernel

theorem Z0_Z6 : (14 : ℤ) • adZ (Zv 0) (Zv 6) = (-9 : ℤ) • Lz + Yv 5 - (14 : ℤ) • Zv 3 := by decide +kernel

theorem ne_zero_facts : Lz ≠ 0 ∧ Yv 1 ≠ 0 ∧ Zv 1 ≠ 0 := by decide +kernel

lemma q_ne_zero {X : Matrix (Fin 7) (Fin 7) ℤ} (h : X ≠ 0) : q X ≠ 0 := by
  intro h0
  apply h
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [q] using this

lemma q_neg (X : Matrix (Fin 7) (Fin 7) ℤ) : q (-X) = -q X := map_neg _ X

lemma q_sub (X Y : Matrix (Fin 7) (Fin 7) ℤ) : q (X - Y) = q X - q Y := map_sub _ X Y

/-- An ideal of a subspace containing `L±`, `L_z` is stable under `ad so(3)`. -/
lemma ideal_adStable {I K : Submodule ℚ M7} (hI : IsIdealIn I K) (hp : q Lp ∈ K) (hm : q Lm ∈ K)
    (hz : q Lz ∈ K) : AdStable I := fun x hx =>
  ⟨hI.2 _ hp x hx, hI.2 _ hm x hx, hI.2 _ hz x hx⟩

lemma adStable_casQ {I : Submodule ℚ M7} (hs : AdStable I) {x : M7} (hx : x ∈ I) : casQ x ∈ I := by
  simp only [casQ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine I.add_mem (I.add_mem (I.smul_of_tower_mem _ ((hs _ (hs x hx).2.2).2.2))
    (hs _ (hs x hx).2.1).1) (hs _ (hs x hx).1).2.1

lemma adStable_inf {I J : Submodule ℚ M7} (hI : AdStable I) (hJ : AdStable J) : AdStable (I ⊓ J) :=
  fun x hx => ⟨⟨(hI x hx.1).1, (hJ x hx.2).1⟩, ⟨(hI x hx.1).2.1, (hJ x hx.2).2.1⟩,
    ⟨(hI x hx.1).2.2, (hJ x hx.2).2.2⟩⟩

lemma V1_adStable : AdStable V1 := fun x hx => by
  have hm : ∀ s, q (Lv s) ∈ V1 := fun s => Submodule.subset_span ⟨s, rfl⟩
  exact ⟨V1_lie (hm 0) hx, V1_lie (hm 1) hx, V1_lie (hm 2) hx⟩

lemma V5_adStable : AdStable V5 := fun _ hx => ad_V5 hx

lemma V3_adStable : AdStable V3 := fun _ hx => ad_V3 hx

lemma Lv_mem_g2 (s : Fin 3) : q (Lv s) ∈ g2.toSubmodule := bQ_mem (Sum.inl s)

lemma Lv_mem_soB (s : Fin 3) : q (Lv s) ∈ soB.toSubmodule := g2_le_soB (bQ_mem (Sum.inl s))

/-- **The parts of an element of an ideal of `g₂` lie in the ideal.** -/
lemma ideal_parts {I : Submodule ℚ M7} (hs : AdStable I) {a b : M7} (ha : a ∈ V1) (hb : b ∈ V5)
    (hab : a + b ∈ I) : a ∈ I ∧ b ∈ I := by
  have hc := adStable_casQ hs hab
  rw [map_add, casQ_V1 ha, casQ_V5 hb] at hc
  have e : a = (1 / 56 : ℚ) • ((60 : ℚ) • (a + b) - ((4 : ℚ) • a + (60 : ℚ) • b)) := by
    rw [smul_add, add_sub_add_right_eq_sub, ← sub_smul, smul_smul]
    norm_num
  have haI : a ∈ I := by
    rw [e]
    exact I.smul_mem _ (I.sub_mem (I.smul_mem _ hab) hc)
  refine ⟨haI, ?_⟩
  have := I.sub_mem hab haI
  rwa [add_sub_cancel_left] at this

/-- **`g₂` is simple.** -/
theorem g2_simple {I : Submodule ℚ M7} (hI : IsIdealIn I g2.toSubmodule) : I = ⊥ ∨ I = g2.toSubmodule := by
  have hs : AdStable I := ideal_adStable hI (Lv_mem_g2 0) (Lv_mem_g2 1) (Lv_mem_g2 2)
  have h1 := V1_irr inf_le_right (adStable_inf hs V1_adStable)
  have h5 := V5_irr inf_le_right (adStable_inf hs V5_adStable)
  have hY : ∀ k, q (Yv k) ∈ g2.toSubmodule := fun k => bQ_mem (Sum.inr k)
  -- `V₁ ⊆ I` forces `V₅ ⊆ I` and conversely
  have h15 : V1 ≤ I → V5 ≤ I := fun hV => by
    have hm : q (Yv 1) ∈ I ⊓ V5 := by
      have := hI.2 _ (hY 0) _ (hV (Submodule.subset_span ⟨1, rfl⟩))
      have e : q (Yv 0) * q Lm - q Lm * q (Yv 0) = -q (Yv 1) := by
        rw [← neg_sub, ← q_adZ, show adZ Lm (Yv 0) = Yv 1 from Y_low 0]
      rw [show (bQ ∘ Sum.inl) 1 = q Lm from rfl, e] at this
      exact ⟨by simpa using I.neg_mem this, Yq_mem 1⟩
    rcases h5 with h | h
    · exact absurd (by rw [h] at hm; simpa using hm) (q_ne_zero ne_zero_facts.2.1)
    · exact h ▸ inf_le_left
  have h51 : V5 ≤ I → V1 ≤ I := fun hV => by
    have hm : q Lz ∈ I ⊓ V1 := by
      have h0 := hI.2 _ (hY 0) _ (hV (Yq_mem 10))
      rw [← q_adZ, Y0_Y10, q_sub, q_smul, q_smul] at h0
      have h5' := I.smul_mem (3 : ℚ) (hV (Yq_mem 5))
      have := I.smul_mem (-1 / 15 : ℚ) (I.add_mem h0 h5')
      refine ⟨?_, Submodule.subset_span ⟨2, rfl⟩⟩
      convert this using 1
      push_cast
      rw [sub_add_cancel, smul_smul]
      norm_num
    rcases h1 with h | h
    · exact absurd (by rw [h] at hm; simpa using hm) (q_ne_zero ne_zero_facts.1)
    · exact h ▸ inf_le_left
  by_cases hne : I = ⊥
  · exact Or.inl hne
  right
  refine le_antisymm hI.1 ?_
  obtain ⟨Y, hYI, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hYg : Y ∈ V1 ⊔ V5 := g2_eq_sup ▸ hI.1 hYI
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hYg
  obtain ⟨haI, hbI⟩ := ideal_parts hs ha hb hYI
  have hboth : V1 ≤ I ∧ V5 ≤ I := by
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := fun e => hY0 (by rw [ha0, e, add_zero])
      rcases h5 with h | h
      · exact absurd (by have : b ∈ I ⊓ V5 := ⟨hbI, hb⟩; rw [h] at this; simpa using this) hb0
      · have : V5 ≤ I := h ▸ inf_le_left
        exact ⟨h51 this, this⟩
    · rcases h1 with h | h
      · exact absurd (by have : a ∈ I ⊓ V1 := ⟨haI, ha⟩; rw [h] at this; simpa using this) ha0
      · have : V1 ≤ I := h ▸ inf_le_left
        exact ⟨this, h15 this⟩
  rw [g2_eq_sup]
  exact sup_le hboth.1 hboth.2

/-- **The parts of an element of an ideal of `so(B)` lie in the ideal** (Casimir eigenvalues `4, 24, 60`). -/
lemma ideal_parts3 {I : Submodule ℚ M7} (hs : AdStable I) {a c b : M7} (ha : a ∈ V1) (hc : c ∈ V3) (hb : b ∈ V5)
    (habc : a + c + b ∈ I) : a ∈ I ∧ c ∈ I ∧ b ∈ I := by
  have h1 := adStable_casQ hs habc
  have h2 := adStable_casQ hs h1
  have e1 : casQ (a + c + b) = (4 : ℚ) • a + (24 : ℚ) • c + (60 : ℚ) • b := by
    rw [map_add, map_add, casQ_V1 ha, casQ_V3 hc, casQ_V5 hb]
  have e2 : casQ (casQ (a + c + b)) = (16 : ℚ) • a + (576 : ℚ) • c + (3600 : ℚ) • b := by
    rw [e1, map_add, map_add, map_smul, map_smul, map_smul, casQ_V1 ha, casQ_V3 hc, casQ_V5 hb, smul_smul,
      smul_smul, smul_smul]
    norm_num
  rw [e1] at h1
  rw [e2] at h2
  -- a = (cas² - 84 cas + 1440) / 1120, c = -(cas² - 64 cas + 240) / 720
  have haI : a ∈ I := by
    have := I.smul_mem (1 / 1120 : ℚ) (I.add_mem (I.sub_mem h2 (I.smul_mem (84 : ℚ) h1))
      (I.smul_mem (1440 : ℚ) habc))
    convert this using 1
    simp only [smul_add, smul_sub, smul_smul]
    module
  have hcI : c ∈ I := by
    have := I.smul_mem (-1 / 720 : ℚ) (I.add_mem (I.sub_mem h2 (I.smul_mem (64 : ℚ) h1))
      (I.smul_mem (240 : ℚ) habc))
    convert this using 1
    simp only [smul_add, smul_sub, smul_smul]
    module
  refine ⟨haI, hcI, ?_⟩
  have := I.sub_mem (I.sub_mem habc haI) hcI
  rwa [show a + c + b - a - c = b by abel] at this

/-- **`so(7, B)` is simple.** -/
theorem soB_simple {I : Submodule ℚ M7} (hI : IsIdealIn I soB.toSubmodule) :
    I = ⊥ ∨ I = soB.toSubmodule := by
  have hs : AdStable I := ideal_adStable hI (Lv_mem_soB 0) (Lv_mem_soB 1) (Lv_mem_soB 2)
  have h1 := V1_irr inf_le_right (adStable_inf hs V1_adStable)
  have h3 := V3_irr inf_le_right (adStable_inf hs V3_adStable)
  have h5 := V5_irr inf_le_right (adStable_inf hs V5_adStable)
  have hY : ∀ k, q (Yv k) ∈ soB.toSubmodule := fun k => g2_le_soB (bQ_mem (Sum.inr k))
  have hZ : ∀ k, q (Zv k) ∈ soB.toSubmodule := fun k => cQ_mem (Sum.inr k)
  have full : ∀ {V : Submodule ℚ M7} {x : M7}, (I ⊓ V = ⊥ ∨ I ⊓ V = V) → x ∈ I → x ∈ V → x ≠ 0 → V ≤ I :=
    fun {V x} h hxI hxV hx0 => by
      rcases h with h | h
      · exact absurd (by have : x ∈ I ⊓ V := ⟨hxI, hxV⟩; rw [h] at this; simpa using this) hx0
      · exact h ▸ inf_le_left
  have hLm : V1 ≤ I → q Lm ∈ I := fun hV => hV (Submodule.subset_span ⟨1, rfl⟩)
  have h13 : V1 ≤ I → V3 ≤ I := fun hV => by
    have := hI.2 _ (hZ 0) _ (hLm hV)
    rw [← neg_sub, ← q_adZ, show adZ Lm (Zv 0) = Zv 1 from Z_low 0] at this
    exact full h3 (by simpa using I.neg_mem this) (Zq_mem 1) (q_ne_zero ne_zero_facts.2.2)
  have h15 : V1 ≤ I → V5 ≤ I := fun hV => by
    have := hI.2 _ (hY 0) _ (hLm hV)
    rw [← neg_sub, ← q_adZ, show adZ Lm (Yv 0) = Yv 1 from Y_low 0] at this
    exact full h5 (by simpa using I.neg_mem this) (Yq_mem 1) (q_ne_zero ne_zero_facts.2.1)
  have hLz : q Lz ∈ V1 := Submodule.subset_span ⟨2, rfl⟩
  have h51 : V5 ≤ I → V1 ≤ I := fun hV => by
    have h0 := hI.2 _ (hY 0) _ (hV (Yq_mem 10))
    rw [← q_adZ, Y0_Y10, q_sub, q_smul, q_smul] at h0
    have hz : q Lz ∈ I := by
      have := I.smul_mem (-1 / 15 : ℚ) (I.add_mem h0 (I.smul_mem (3 : ℚ) (hV (Yq_mem 5))))
      convert this using 1
      push_cast
      rw [sub_add_cancel, smul_smul]
      norm_num
    exact full h1 hz hLz (q_ne_zero ne_zero_facts.1)
  have h31 : V3 ≤ I → V1 ≤ I := fun hV => by
    have hb := hI.2 _ (hZ 0) _ (hV (Zq_mem 6))
    rw [← q_adZ] at hb
    have e : q (adZ (Zv 0) (Zv 6)) = (-9 / 14 : ℚ) • q Lz + (1 / 14 : ℚ) • q (Yv 5) + (-1 : ℚ) • q (Zv 3) := by
      have h := congrArg q Z0_Z6
      rw [q_smul, q_sub, q_add, q_smul, q_smul] at h
      push_cast at h
      have e1 : q (adZ (Zv 0) (Zv 6)) = (1 / 14 : ℚ) • ((14 : ℚ) • q (adZ (Zv 0) (Zv 6))) := by
        rw [smul_smul]
        norm_num
      rw [e1, h]
      module
    rw [e, add_right_comm] at hb
    obtain ⟨hzI, -, -⟩ := ideal_parts3 hs (V1.smul_mem _ hLz) (V3.smul_mem _ (Zq_mem 3))
      (V5.smul_mem _ (Yq_mem 5)) hb
    have := I.smul_mem (-14 / 9 : ℚ) hzI
    rw [smul_smul] at this
    norm_num at this
    exact full h1 this hLz (q_ne_zero ne_zero_facts.1)
  by_cases hne : I = ⊥
  · exact Or.inl hne
  right
  refine le_antisymm hI.1 ?_
  obtain ⟨Y, hYI, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hYs : Y ∈ V1 ⊔ V3 ⊔ V5 := soB_eq_sup3 ▸ hI.1 hYI
  obtain ⟨ac, hac, b, hb, rfl⟩ := Submodule.mem_sup.mp hYs
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hac
  obtain ⟨haI, hcI, hbI⟩ := ideal_parts3 hs ha hc hb hYI
  have hV1 : V1 ≤ I := by
    by_cases ha0 : a = 0
    · by_cases hc0 : c = 0
      · have hb0 : b ≠ 0 := fun e => hY0 (by rw [ha0, hc0, e]; simp)
        exact h51 (full h5 hbI hb hb0)
      · exact h31 (full h3 hcI hc hc0)
    · exact full h1 haI ha ha0
  rw [soB_eq_sup3]
  exact sup_le (sup_le hV1 (h13 hV1)) (h15 hV1)

end G2Phi
