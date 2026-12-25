import LeanFS.SymPattern
import LeanFS.SymCut

/-!
# Core holes: closed shells dropped, closed shells without order, tables cut on the hole side (hexpr R32, step 4b)

The class of a pair of CSFs with core holes (M96: internal holes ≤ 2, external electrons ≤ 2), after
`notes/PLAN_symbolic_20261217_ja.md`, step 4b; `docs/SHELL_ENGINE.md` sections 2, 9 and 27.

**A. The core drops out (section 9 for spin-orbitals).** `kw S l x`: the creators of the orbitals `l` on `x`. For
states `x`, `y` without the orbitals of `l` (`WT {u | u ∉ l}`), `l` without repetition and of even length:
`kw_inner` (`⟪K x, K y⟫ = ⟪x, y⟫`), **`core_one`**, **`core_two`** (the contractions of one- and two-electron words with
the core) and **`core_ham`**: the element of `H` with any `h`, `V` (`V a b c d = V c d a b`) between `K x` and `K y` is
the element of `H` with `h_eff(a, b) = h(a, b) + Σ_(k∈K) (V a b k k − V a k k b)` between `x` and `y`, plus
`E_core ⟪x, y⟫`, `E_core = Σ_k h k k + ½ Σ_k Σ_m (V k k m m − V k m m k)`. `ev_filled`, `ev_core`: the closed steps of a
chain whose state is a number times the word of all its orbitals are `kw`; `posAlg_WT`: the rest of the CSF has no
orbital of those shells.

**A'. A closed core for `H_SO2` and `H_SS` (hexpr R42, SE 19.5 (i)).** `Vso`, `Vss`: the operators written as
`½ Σ V a⁺_a a⁺_c a_d a_b` with `V` symmetrized in the two electrons, so `V a b c d = V c d a b` for any `G`. **`core_so2`**:
a closed core leaves a one-electron term of spin rank 1, `2 G(pq|kk) − G(pk|kq) − G(kq|pk)`, and no energy
(`tr s = 0`); **`so2_core_g`**: with `G = g + 2 gᵀ` this is hexpr's `2 g(pq|kk) − 3 g(pk|kq) − 3 g(kq|pk)`.
**`core_ss`**: for `d` symmetric and traceless the core adds nothing. `spinHalf`: `σ/2` satisfies the hypotheses on `s`.

**B. Closed shells without order.** The positions are one set `X`: the shells that occur in the pair.
**`pattern_alg`**: two namings that coincide at the same places give the same element of any polynomials in `X`.
`At p l o A n`: the chain `A` is the CSF with the closed steps `l` (any order) and the open steps `o` (this order), named
by `p`. **`same_pattern_closed`**: the coefficient of a label written in positions is the same for two namings; a
closed shell counts only by which shells of the other CSF it coincides with.

**C. A table cut on the hole side** (section 2, caution (c)). `Tree.trough`: the smallest number of electrons on the
way. **`Tree.val_cut_ge`**: if the way never goes below `M`, the states with at least `M` electrons give the element of
the whole shell. **`trough_six`**: the six products go 0 (`CC`, `AA`), 1 (`CA`, `CCA`, `CAA`) or 2 (`CCAA`) electrons
below the smaller end. So the elements between states with at most `N` holes are made from the states with at most
`N + 2` holes (`N + 1` without `CCAA`).

**D. The counts of M96.** `tr` exchanges bra and ket of a pattern of `pats2`; `ly_tr`: it maps the 33 patterns of
`ly_ord` to themselves and is an involution; **`ly_sym`**: 9 of them are fixed. The pairs (internal, external) up to
transposition: `(33² + 9²) / 2 = 585`. The 337 with at most two electrons moved are counted in `checks/check_core.py`.

**Not here:** the form of section 9 with `[κ]/[γ]` (shells with an irrep; `check_shell_rules.py`, part 5); one theorem
putting `ev_core`, `posAlg_WT` and `core_ham` together on a chain; the link of `Sys.csf` and `chain` (by reading the
definitions, as in `SymChain`).
-/

open scoped InnerProductSpace
namespace CfpCar
namespace Fock
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-! ### A. The core: spin-orbitals filled in bra and ket -/
section Core
variable {ι : Type*} [DecidableEq ι]

/-- the core `l` filled on top of the state `x` -/
def kw (S : Fock F ι) (l : List ι) (x : F) : F := l.foldr (fun u z => S.cr u z) x

lemma kw_W (S : Fock F ι) {x : F} (h : x ∈ S.W) : ∀ l, S.kw l x ∈ S.W
  | [] => h
  | u :: l => S.cr_W u (kw_W S h l)

lemma WT_W (S : Fock F ι) {T : Set ι} {x : F} (h : x ∈ S.WT T) : x ∈ S.W :=
  Submodule.span_mono (Set.image_subset_range _ _) h

lemma cr_kw (S : Fock F ι) {x : F} (h : x ∈ S.W) (u : ι) : ∀ l, u ∈ l → S.cr u (S.kw l x) = 0
  | [], hu => by simp at hu
  | v :: l, hu => by
    have e := S.cr_anti_W u v (S.kw_W h l)
    change S.cr u (S.cr v (S.kw l x)) = 0
    by_cases huv : u = v
    · subst huv
      have h2 : (2 : ℂ) • S.cr u (S.cr u (S.kw l x)) = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · rw [e, cr_kw S h u l ((List.mem_cons.1 hu).resolve_left huv), map_zero, neg_zero]

lemma cr_kw_off (S : Fock F ι) {x : F} (h : x ∈ S.W) (u : ι) : ∀ l, S.cr u (S.kw l x) = (-1 : ℂ) ^ l.length • S.kw l (S.cr u x)
  | [] => by simp [kw]
  | v :: l => by
    change S.cr u (S.cr v (S.kw l x)) = _ • S.cr v (S.kw l (S.cr u x))
    rw [S.cr_anti_W u v (S.kw_W h l), cr_kw_off S h u l, map_smul, List.length_cons, pow_succ]; simp

lemma an_kw_off (S : Fock F ι) (x : F) (u : ι) : ∀ l, u ∉ l → S.an u (S.kw l x) = (-1 : ℂ) ^ l.length • S.kw l (S.an u x)
  | [], _ => by simp [kw]
  | v :: l, hu => by
    have h1 : u ≠ v := fun e => hu (e ▸ List.mem_cons_self)
    have h2 : u ∉ l := fun e => hu (List.mem_cons_of_mem _ e)
    have e := eq_sub_of_add_eq (S.car v u (S.kw l x))
    rw [ite_eq_right (fun e => h1 e.symm)] at e
    change S.an u (S.cr v (S.kw l x)) = _ • S.cr v (S.kw l (S.an u x))
    rw [e, an_kw_off S x u l h2, map_smul, List.length_cons, pow_succ]; simp

lemma kw_zero (S : Fock F ι) : ∀ l, S.kw l 0 = 0
  | [] => rfl
  | u :: l => by change S.cr u (S.kw l 0) = 0; rw [kw_zero S l, map_zero]

/-- **A core filled in both states drops out of the scalar product.** -/
lemma kw_inner (S : Fock F ι) (x : F) {y : F} : ∀ {l : List ι}, l.Nodup → (∀ u ∈ l, S.an u y = 0) → ⟪S.kw l x, S.kw l y⟫_ℂ = ⟪x, y⟫_ℂ
  | [], _, _ => rfl
  | u :: l, hn, hy => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have e := eq_sub_of_add_eq (S.car u u (S.kw l y))
    rw [ite_eq_left rfl, an_kw_off S y u l h1, hy u List.mem_cons_self] at e
    change ⟪S.cr u (S.kw l x), S.cr u (S.kw l y)⟫_ℂ = _
    rw [S.adj, e, kw_zero, smul_zero, map_zero, sub_zero]
    exact kw_inner S x h2 fun v hv => hy v (List.mem_cons_of_mem _ hv)

lemma an_anti_W (S : Fock F ι) (u v : ι) {x : F} (h : x ∈ S.W) : S.an u (S.an v x) = -S.an v (S.an u x) := by
  have hW : ∀ w {z : F}, z ∈ S.W → S.an w z ∈ S.W := fun w z hz => by
    have hz' : z ∈ S.WT Set.univ := Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l, by simp, rfl⟩) hz
    exact S.WT_W (S.an_WT _ w hz').1
  have key : ∀ z ∈ S.W, ⟪z, S.an u (S.an v x) + S.an v (S.an u x)⟫_ℂ = 0 := fun z hz => by
    rw [inner_add_right, ← S.adj, ← S.adj, ← S.adj, ← S.adj, ← inner_add_left, S.cr_anti_W v u hz, neg_add_cancel, inner_zero_left]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (key _ (Submodule.add_mem _ (hW u (hW v h)) (hW v (hW u h)))))

/-- `1` if `u = v` is in the core -/
def kd (l : List ι) (u v : ι) : ℂ := if u ∈ l ∧ u = v then 1 else 0

lemma kd_l {l : List ι} {u v : ι} (h : u ∉ l) : kd l u v = 0 := ite_eq_right fun h' => h h'.1

lemma kd_r {l : List ι} {u v : ι} (h : v ∉ l) : kd l u v = 0 := ite_eq_right fun (h' : u ∈ l ∧ u = v) => h (h'.2 ▸ h'.1)

variable {S : Fock F ι} {l : List ι} {x y : F}

lemma in_cr (S : Fock F ι) (x z : F) (u : ι) : ⟪x, S.cr u z⟫_ℂ = ⟪S.an u x, z⟫_ℂ := by
  rw [← inner_conj_symm, S.adj, inner_conj_symm]

lemma cr_an_kw (S : Fock F ι) {l : List ι} {y : F} (hy : y ∈ S.W) (a b : ι) (ha : a ∈ l) :
    S.cr a (S.an b (S.kw l y)) = if a = b then S.kw l y else 0 := by
  have e := eq_sub_of_add_eq (S.car a b (S.kw l y))
  rw [S.cr_kw hy a l ha, map_zero] at e
  exact (sub_eq_zero.1 e.symm).symm

/-- One-electron word between states with the core `l` filled. -/
theorem core_one (hl : l.Nodup) (he : Even l.length) (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l}) (a b : ι) :
    ⟪S.kw l x, S.cr a (S.an b (S.kw l y))⟫_ℂ = ⟪x, S.cr a (S.an b y)⟫_ℂ + kd l a b * ⟪x, y⟫_ℂ := by
  have ox : ∀ u ∈ l, S.an u x = 0 := fun u hu => (S.an_WT _ u hx).2 (by simpa using hu)
  have oy : ∀ u ∈ l, S.an u y = 0 := fun u hu => (S.an_WT _ u hy).2 (by simpa using hu)
  have Wx := S.WT_W hx; have Wy := S.WT_W hy
  by_cases ha : a ∈ l
  · have e1 : ⟪x, S.cr a (S.an b y)⟫_ℂ = 0 := by rw [← inner_conj_symm, S.adj, ox a ha, inner_zero_right, map_zero]
    have e2 := S.cr_an_kw Wy a b ha
    rw [e1, e2, zero_add, kd]
    split_ifs with h1 h2 h2
    · rw [S.kw_inner x hl oy, one_mul]
    · exact absurd ⟨ha, h1⟩ h2
    · exact absurd h2.2 h1
    · rw [inner_zero_right, zero_mul]
  · rw [← inner_conj_symm, S.adj, S.an_kw_off x a l ha, he.neg_one_pow, one_smul, kd, ite_eq_right (fun h => ha h.1), zero_mul, add_zero, inner_conj_symm]
    by_cases hb : b ∈ l
    · rw [oy b hb, map_zero, inner_zero_right, ← S.adj, S.cr_kw (S.WT_W (S.an_WT _ a hx).1) b l hb, inner_zero_left]
    · rw [S.an_kw_off y b l hb, he.neg_one_pow, one_smul, S.kw_inner _ hl (fun u hu => (S.an_WT _ u (S.an_WT _ b hy).1).2 (by simpa using hu)),
        ← inner_conj_symm, ← S.adj, inner_conj_symm]

lemma an_off {y : F} (hy : y ∈ S.WT {u | u ∉ l}) (b : ι) : S.an b y ∈ S.WT {u | u ∉ l} := (S.an_WT _ b hy).1

lemma an_in {y : F} (hy : y ∈ S.WT {u | u ∉ l}) {b : ι} (hb : b ∈ l) : S.an b y = 0 := (S.an_WT _ b hy).2 (by simpa using hb)

lemma an_kw_even (he : Even l.length) (y : F) {b : ι} (hb : b ∉ l) : S.an b (S.kw l y) = S.kw l (S.an b y) := by
  rw [S.an_kw_off y b l hb, he.neg_one_pow, one_smul]

lemma anW (S : Fock F ι) (b : ι) {z : F} (hz : z ∈ S.W) : S.an b z ∈ S.W :=
  S.WT_W (S.an_WT Set.univ b (Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l, by simp, rfl⟩) hz)).1

/-- The two-electron word when the first creator is not in the core. -/
private lemma core_two_aux (hl : l.Nodup) (he : Even l.length) (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l}) (c d b : ι) :
    ⟪S.kw l x, S.cr c (S.an d (S.an b (S.kw l y)))⟫_ℂ = ⟪x, S.cr c (S.an d (S.an b y))⟫_ℂ + kd l c d * ⟪x, S.an b y⟫_ℂ
      - kd l c b * ⟪x, S.an d y⟫_ℂ := by
  have Wy := S.WT_W hy
  by_cases hb : b ∈ l
  · by_cases hd : d ∈ l
    · have z : ∀ {u : ι}, u ∈ l → ⟪S.kw l x, S.an u (S.kw l y)⟫_ℂ = 0 := fun hu => by
        rw [← S.adj, S.cr_kw (S.WT_W hx) _ l hu, inner_zero_left]
      rw [an_in hy hb, an_in hy hd]
      simp only [map_zero, inner_zero_right, mul_zero, add_zero, sub_zero]
      by_cases hc : c ∈ l
      · have e2 := eq_sub_of_add_eq' (S.car c d (S.an b (S.kw l y)))
        rw [S.cr_an_kw Wy c b hc] at e2
        rw [e2]
        have i0 : ∀ (p : Prop) [Decidable p] (u : ι), u ∈ l → ⟪S.kw l x, if p then S.an u (S.kw l y) else 0⟫_ℂ = 0 := fun p _ u hu => by
          split_ifs
          exacts [z hu, inner_zero_right _]
        rw [inner_sub_right, i0 _ b hb, apply_ite (S.an d), map_zero, i0 _ d hd, sub_zero]
      · rw [in_cr, an_kw_even he x hc, ← S.adj, S.cr_kw (S.WT_W (an_off hx c)) d l hd, inner_zero_left]
    · rw [S.an_anti_W d b (S.kw_W Wy l), an_kw_even he y hd, map_neg, inner_neg_right, core_one hl he hx (an_off hy d), an_in hy hb]
      rw [S.an_anti_W b d Wy, an_in hy hb, kd_r hd]
      simp
  · rw [an_kw_even he y hb, core_one hl he hx (an_off hy b), kd_r hb]
    simp

/-- **Two-electron word between states with the core `l` filled**: the word itself, the direct and exchange contractions
with the core, and the core alone. -/
theorem core_two (hl : l.Nodup) (he : Even l.length) (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l}) (a c d b : ι) :
    ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ = ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ
      + kd l a b * ⟪x, S.cr c (S.an d y)⟫_ℂ + kd l c d * ⟪x, S.cr a (S.an b y)⟫_ℂ
      - kd l a d * ⟪x, S.cr c (S.an b y)⟫_ℂ - kd l c b * ⟪x, S.cr a (S.an d y)⟫_ℂ
      + (kd l a b * kd l c d - kd l a d * kd l c b) * ⟪x, y⟫_ℂ := by
  have Wy := S.WT_W hy
  have Wk := S.kw_W Wy l
  by_cases ha : a ∈ l
  · by_cases hc : c ∈ l
    · simp only [in_cr S x, an_in hx ha, an_in hx hc, inner_zero_left, mul_zero, add_zero, sub_zero, zero_add]
      by_cases hb : b ∈ l
      · by_cases hd : d ∈ l
        · have e2 := eq_sub_of_add_eq' (S.car c d (S.an b (S.kw l y)))
          rw [S.cr_an_kw Wy c b hc] at e2
          have e3 : S.cr a (S.cr c (S.an d (S.an b (S.kw l y)))) = (kd l a b * kd l c d - kd l a d * kd l c b) • S.kw l y := by
            rw [e2, map_sub, sub_smul]
            congr 1
            · simp only [kd, ha, hc, true_and]
              by_cases h : c = d <;> simp [h, S.cr_an_kw Wy a b ha]
            · simp only [kd, ha, hc, true_and]
              by_cases h : c = b <;> simp [h, S.cr_an_kw Wy a d ha]
          rw [e3, inner_smul_right, S.kw_inner x hl fun u hu => an_in hy hu]
        · rw [S.an_anti_W d b Wk, an_kw_even he y hd, map_neg, S.cr_an_kw (S.WT_W (an_off hy d)) c b hc, kd_r hd, kd_r hd]
          split_ifs <;> simp [S.cr_kw (S.WT_W (an_off hy d)) a l ha]
      · rw [an_kw_even he y hb, S.cr_an_kw (S.WT_W (an_off hy b)) c d hc, kd_r hb, kd_r hb]
        split_ifs <;> simp [S.cr_kw (S.WT_W (an_off hy b)) a l ha]
    · rw [S.cr_anti_W a c (S.anW d (S.anW b Wk)), inner_neg_right, in_cr, an_kw_even he x hc, core_two_aux hl he (an_off hx c) hy,
        S.cr_anti_W a c (S.anW d (S.anW b Wy)), inner_neg_right, kd_l hc, kd_l hc]
      simp only [in_cr S x]
      ring
  · rw [in_cr, an_kw_even he x ha, core_two_aux hl he (an_off hx a) hy, kd_l ha, kd_l ha]
    simp only [in_cr S x]
    ring

section Sums
variable [Fintype ι] (l)

lemma kd_sum1 (a : ι) (f : ι → ℂ) : ∑ b, kd l a b * f b = if a ∈ l.toFinset then f a else 0 := by
  by_cases h : a ∈ l <;> simp [kd, h]

lemma kd_sum (f : ι → ι → ℂ) : ∑ a, ∑ b, kd l a b * f a b = ∑ k ∈ l.toFinset, f k k := by
  simp only [kd_sum1, Finset.sum_ite_mem, Finset.univ_inter]

lemma kd_ab (G : ι → ι → ι → ι → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, kd l a b * G a b c d = ∑ c, ∑ d, ∑ k ∈ l.toFinset, G k k c d := by
  simp only [← Finset.mul_sum]
  rw [kd_sum l fun a b => ∑ c, ∑ d, G a b c d, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma kd_cd (G : ι → ι → ι → ι → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, kd l c d * G a b c d = ∑ a, ∑ b, ∑ k ∈ l.toFinset, G a b k k :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => kd_sum l _

lemma kd_cb (G : ι → ι → ι → ι → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, kd l c b * G a b c d = ∑ a, ∑ d, ∑ k ∈ l.toFinset, G a k k d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm, kd_sum l fun c b => ∑ d, G a b c d, Finset.sum_comm]

lemma kd_ad (G : ι → ι → ι → ι → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, kd l a d * G a b c d = ∑ c, ∑ b, ∑ k ∈ l.toFinset, G k b c k := by
  have e : ∀ a, ∑ b, ∑ c, ∑ d, kd l a d * G a b c d = ∑ d, kd l a d * ∑ c, ∑ b, G a b c d := fun a => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun d c => ∑ b, kd l a d * G a b c d)]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp only [e]
  rw [kd_sum l fun a d => ∑ c, ∑ b, G a b c d, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
end Sums

/-- **The core energy and the effective one-electron integrals** (section 9, spin-orbitals): `V a b c d` multiplies
`½ a⁺_a a⁺_c a_d a_b`. -/
theorem core_ham [Fintype ι] (hl : l.Nodup) (he : Even l.length) (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l})
    (h : ι → ι → ℂ) (V : ι → ι → ι → ι → ℂ) (hV : ∀ a b c d, V a b c d = V c d a b) :
    ∑ a, ∑ b, h a b * ⟪S.kw l x, S.cr a (S.an b (S.kw l y))⟫_ℂ +
        (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, V a b c d * ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ =
      ∑ a, ∑ b, (h a b + ∑ k ∈ l.toFinset, (V a b k k - V a k k b)) * ⟪x, S.cr a (S.an b y)⟫_ℂ +
        (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, V a b c d * ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ +
      (∑ k ∈ l.toFinset, h k k + (1 / 2 : ℂ) * ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, (V k k m m - V k m m k)) * ⟪x, y⟫_ℂ := by
  set W : ι → ι → ℂ := fun a b => ⟪x, S.cr a (S.an b y)⟫_ℂ with hW
  set n := ⟪x, y⟫_ℂ with hn
  have t1 : ∑ a, ∑ b, h a b * ⟪S.kw l x, S.cr a (S.an b (S.kw l y))⟫_ℂ = ∑ a, ∑ b, h a b * W a b + ∑ k ∈ l.toFinset, h k k * n := by
    rw [← kd_sum l fun a b => h a b * n]
    simp only [← Finset.sum_add_distrib, core_one hl he hx hy]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hW, hn]; ring
  have t2 : ∀ a b c d, V a b c d * ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ =
      V a b c d * ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ + kd l a b * (V a b c d * W c d) + kd l c d * (V a b c d * W a b)
        - kd l a d * (V a b c d * W c b) - kd l c b * (V a b c d * W a d) + kd l a b * (kd l c d * (V a b c d * n))
        - kd l a d * (kd l c b * (V a b c d * n)) := fun a b c d => by
    rw [core_two hl he hx hy]; simp only [hW, hn]; ring
  have c1 : ∑ c, ∑ d, ∑ k ∈ l.toFinset, kd l c d * (V k k c d * n) = ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k k m m * n := by
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => kd_sum l _
  have c2 : ∑ c, ∑ b, ∑ k ∈ l.toFinset, kd l c b * (V k b c k * n) = ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k m m k * n := by
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => kd_sum l fun c b => V k b c k * n
  have d1 : ∑ c, ∑ d, ∑ k ∈ l.toFinset, V k k c d * W c d = ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a b k k * W a b := by simp only [fun k c d => hV k k c d]
  have e1 : ∑ c, ∑ b, ∑ k ∈ l.toFinset, V k b c k * W c b = ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a k k b * W a b :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by rw [hV]
  have r1 : ∑ a, ∑ b, (h a b + ∑ k ∈ l.toFinset, (V a b k k - V a k k b)) * W a b = ∑ a, ∑ b, h a b * W a b
      + ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a b k k * W a b - ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a k k b * W a b := by
    simp only [add_mul, Finset.sum_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have r2 : (∑ k ∈ l.toFinset, h k k + (1 / 2 : ℂ) * ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, (V k k m m - V k m m k)) * n =
      ∑ k ∈ l.toFinset, h k k * n + (1 / 2 : ℂ) * (∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k k m m * n
        - ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k m m k * n) := by
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib]; ring
  have t3 : ∑ a, ∑ b, ∑ c, ∑ d, V a b c d * ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ =
      ∑ a, ∑ b, ∑ c, ∑ d, V a b c d * ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ
        + 2 * ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a b k k * W a b - 2 * ∑ a, ∑ b, ∑ k ∈ l.toFinset, V a k k b * W a b
        + ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k k m m * n - ∑ k ∈ l.toFinset, ∑ m ∈ l.toFinset, V k m m k * n := by
    simp only [t2, Finset.sum_add_distrib, Finset.sum_sub_distrib, kd_ab, kd_cd, kd_ad, kd_cb, c1, c2, d1, e1]; ring
  rw [t1, t3, r1, r2]; ring
end Core

/-! ### A'. A closed core for `H_SO2` and `H_SS` (hexpr R42, SE 19.5 (i)) -/
section CoreRank
variable {O : Type*}

/-- `½ Σ V a⁺_a a⁺_c a_d a_b = Σ G_u(pq|rs) N[s_u(pq) E(rs)]` -/
def Vso (G : Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (a b c d : O × Fin 2) : ℂ :=
  ∑ u, (G u a.1 b.1 c.1 d.1 * s u a.2 b.2 * (if c.2 = d.2 then 1 else 0) +
    G u c.1 d.1 a.1 b.1 * s u c.2 d.2 * (if a.2 = b.2 then 1 else 0))

/-- `½ Σ V a⁺_a a⁺_c a_d a_b = Σ D_ij(pq|rs) N[s_i(pq) s_j(rs)]` -/
def Vss (D : Fin 3 → Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (a b c d : O × Fin 2) : ℂ :=
  2 * ∑ i, ∑ j, D i j a.1 b.1 c.1 d.1 * (s i a.2 b.2 * s j c.2 d.2)

lemma Vso_symm (G : Fin 3 → O → O → O → O → ℂ) (s) (a b c d : O × Fin 2) : Vso G s a b c d = Vso G s c d a b := by
  unfold Vso; exact Finset.sum_congr rfl fun u _ => add_comm _ _

lemma Vss_symm (D : Fin 3 → Fin 3 → O → O → O → O → ℂ) (s) (h1 : ∀ i j p q r t, D i j p q r t = D j i p q r t)
    (h2 : ∀ i j p q r t, D i j p q r t = D i j r t p q) (a b c d : O × Fin 2) : Vss D s a b c d = Vss D s c d a b := by
  unfold Vss; rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h1 j i, h2 i j]; ring

/-- the mean field of the core: spin rank 1, `2 G(pq|kk) − G(pk|kq) − G(kq|pk)` -/
theorem Vso_core (G : Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (hs : ∀ u, s u 0 0 + s u 1 1 = 0)
    (K : Finset O) (a b : O × Fin 2) :
    ∑ k ∈ K ×ˢ (Finset.univ : Finset (Fin 2)), (Vso G s a b k k - Vso G s a k k b) =
      ∑ u, (∑ k ∈ K, (2 * G u a.1 b.1 k k - G u a.1 k k b.1 - G u k b.1 a.1 k)) * s u a.2 b.2 := by
  obtain ⟨p, x⟩ := a; obtain ⟨q, y⟩ := b
  simp only [Finset.sum_product, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := K)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Vso, Fin.sum_univ_two, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := hs u
  have h' : s u 1 1 = - s u 0 0 := by linear_combination h
  fin_cases x <;> fin_cases y <;> simp [h'] <;> ring

theorem Vso_Ecore (G : Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (hs : ∀ u, s u 0 0 + s u 1 1 = 0)
    (K : Finset O) : ∑ k ∈ K ×ˢ (Finset.univ : Finset (Fin 2)), ∑ m ∈ K ×ˢ (Finset.univ : Finset (Fin 2)),
      (Vso G s k k m m - Vso G s k m m k) = 0 := by
  simp only [Vso_core G s hs K]
  rw [Finset.sum_product]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib, ← mul_add, hs, mul_zero, Finset.sum_const_zero]

/-- with `G = g + 2 gᵀ`, `g` antisymmetric in its first pair: the form of hexpr -/
theorem so2_core_g (g : O → O → O → O → ℂ) (hg : ∀ p q r t, g p q r t = - g q p r t) (K : Finset O) (p q : O) :
    ∑ k ∈ K, (2 * (g p q k k + 2 * g k k p q) - (g p k k q + 2 * g k q p k) - (g k q p k + 2 * g p k k q)) =
      ∑ k ∈ K, (2 * g p q k k - 3 * g p k k q - 3 * g k q p k) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : g k k p q = 0 := by linear_combination (1 / 2 : ℂ) * hg k k p q
  rw [h]; ring

/-- the core adds nothing to the spin–spin operator -/
theorem Vss_core (D : Fin 3 → Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hs : ∀ u, s u 0 0 + s u 1 1 = 0)
    (hc : ∀ i j x y, ∑ z, (s i x z * s j z y + s j x z * s i z y) = if i = j then (if x = y then 1 / 2 else 0) else 0)
    (h1 : ∀ i j p q r t, D i j p q r t = D j i p q r t) (h0 : ∀ p q r t, ∑ i, D i i p q r t = 0)
    (K : Finset O) (a b : O × Fin 2) :
    ∑ k ∈ K ×ˢ (Finset.univ : Finset (Fin 2)), (Vss D s a b k k - Vss D s a k k b) = 0 := by
  obtain ⟨p, x⟩ := a; obtain ⟨q, y⟩ := b
  rw [Finset.sum_product]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_sub_distrib]
  have e1 : ∑ z, Vss D s (p, x) (q, y) (k, z) (k, z) = 0 := by
    simp only [Vss, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_two, hs, mul_zero, mul_zero]
  have e2 : ∑ z, Vss D s (p, x) (k, z) (k, z) (q, y) = 0 := by
    have : ∑ z, Vss D s (p, x) (k, z) (k, z) (q, y) =
        ∑ i, ∑ j, D i j p k k q * ∑ z, (s i x z * s j z y + s j x z * s i z y) := by
      have sw : ∑ i, ∑ j, D i j p k k q * ∑ z, s j x z * s i z y = ∑ i, ∑ j, D i j p k k q * ∑ z, s i x z * s j z y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h1]
      simp only [Finset.sum_add_distrib, mul_add, sw, ← two_mul]
      simp only [Vss, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [this]
    simp only [hc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs
    · rw [← Finset.sum_mul, h0, zero_mul]
    · simp
  rw [e1, e2, sub_zero]

/-- the spin matrices `σ/2` satisfy the hypotheses `hs` and `hc` -/
noncomputable def spinHalf : Fin 3 → Fin 2 → Fin 2 → ℂ :=
  ![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0], !![1 / 2, 0; 0, -1 / 2]]

lemma spinHalf_tr (u : Fin 3) : spinHalf u 0 0 + spinHalf u 1 1 = 0 := by
  fin_cases u <;> simp [spinHalf]
  ring

lemma spinHalf_anti (i j : Fin 3) (x y : Fin 2) :
    ∑ z, (spinHalf i x z * spinHalf j z y + spinHalf j x z * spinHalf i z y) =
      if i = j then (if x = y then 1 / 2 else 0) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [spinHalf, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

variable [DecidableEq O] {S : Fock F (O × Fin 2)} {l : List (O × Fin 2)} {x y : F}

/-- **The closed core of `H_SO2`**: one-electron, spin rank 1, no core energy. -/
theorem core_so2 [Fintype O] (hl : l.Nodup) (he : Even l.length) (K : Finset O) (hK : l.toFinset = K ×ˢ Finset.univ)
    (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l})
    (G : Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (hs : ∀ u, s u 0 0 + s u 1 1 = 0) :
    (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, Vso G s a b c d * ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ =
      ∑ a, ∑ b, (∑ u, (∑ k ∈ K, (2 * G u a.1 b.1 k k - G u a.1 k k b.1 - G u k b.1 a.1 k)) * s u a.2 b.2) *
          ⟪x, S.cr a (S.an b y)⟫_ℂ +
        (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, Vso G s a b c d * ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ := by
  have h := core_ham hl he hx hy (fun _ _ => 0) (Vso G s) (Vso_symm G s)
  rw [hK, Vso_Ecore G s hs K] at h
  simpa only [Vso_core G s hs K, zero_mul, zero_add, Finset.sum_const_zero, mul_zero, add_zero] using h

/-- **The closed core of `H_SS`** adds nothing. -/
theorem core_ss [Fintype O] (hl : l.Nodup) (he : Even l.length) (K : Finset O) (hK : l.toFinset = K ×ˢ Finset.univ)
    (hx : x ∈ S.WT {u | u ∉ l}) (hy : y ∈ S.WT {u | u ∉ l})
    (D : Fin 3 → Fin 3 → O → O → O → O → ℂ) (s : Fin 3 → Fin 2 → Fin 2 → ℂ) (hs : ∀ u, s u 0 0 + s u 1 1 = 0)
    (hc : ∀ i j x y, ∑ z, (s i x z * s j z y + s j x z * s i z y) = if i = j then (if x = y then 1 / 2 else 0) else 0)
    (h1 : ∀ i j p q r t, D i j p q r t = D j i p q r t) (h2 : ∀ i j p q r t, D i j p q r t = D i j r t p q)
    (h0 : ∀ p q r t, ∑ i, D i i p q r t = 0) :
    (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, Vss D s a b c d * ⟪S.kw l x, S.cr a (S.cr c (S.an d (S.an b (S.kw l y))))⟫_ℂ =
      (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, Vss D s a b c d * ⟪x, S.cr a (S.cr c (S.an d (S.an b y)))⟫_ℂ := by
  have h := core_ham hl he hx hy (fun _ _ => 0) (Vss D s) (Vss_symm D s h1 h2)
  simpa only [hK, Vss_core D s hs hc h1 h0 K, zero_mul, zero_add, Finset.sum_const_zero, mul_zero, add_zero] using h
end CoreRank

/-! ### B. The pattern theorem with closed shells free: one set `X` of positions (shells of the pair) -/
section PatternX
variable {P P' Q X K : Type*} [DecidableEq P] [DecidableEq P'] [DecidableEq Q]

/-- **Polynomials in positions**: two namings that coincide at the same places give the same element. -/
theorem pattern_alg (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) {p : X → P} {p' : X → P'}
    (h : ∀ x y, p x = p y ↔ p' x = p' y) (A O B : Alg (X × Q)) :
    ⟪S.st (ren (Prod.map p id) A), S.ev (ren (Prod.map p id) O) (S.st (ren (Prod.map p id) B))⟫_ℂ =
      ⟪S'.st (ren (Prod.map p' id) A), S'.ev (ren (Prod.map p' id) O) (S'.st (ren (Prod.map p' id) B))⟫_ℂ := by
  let U := Set.range p'
  let q : X → U := Set.rangeFactorization p'
  let π : U → P := fun u => p u.2.choose
  have hπq : π ∘ q = p := funext fun x => (h _ _).2 (q x).2.choose_spec
  have hπ : Function.Injective π := fun u v e => Subtype.ext (by
    rw [← u.2.choose_spec, ← v.2.choose_spec]; exact (h _ _).1 e)
  have hv : (Subtype.val : U → P') ∘ q = p' := rfl
  have e1 : Function.Injective (Prod.map π (id : Q → Q)) := hπ.prodMap Function.injective_id
  have e2 : Function.Injective (Prod.map (Subtype.val : U → P') (id : Q → Q)) := Subtype.val_injective.prodMap Function.injective_id
  have m := (me_ren S (S'.comap _ e2) _ e1 (ren (Prod.map q id) A) (ren (Prod.map q id) O) (ren (Prod.map q id) B)).trans
    (me_ren S' (S'.comap _ e2) _ e2 _ _ _).symm
  simp only [ren_comp, Prod.map_comp_map, hπq, hv, Function.comp_id] at m
  exact m

/-- The state of a CSF written in positions: closed steps `l` in any order, then the open steps `o`. -/
noncomputable def posAlg (l o : List (X × Step Q)) (g : ℕ) : Alg (X × Q) := (l.map nfac).prod * chain o g

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma ren_posAlg (p : X → P) (l o : List (X × Step Q)) (g : ℕ) :
    ren (Prod.map p id) (posAlg l o g) = ((l.map (Prod.map p id)).map nfac).prod * chain (o.map (Prod.map p id)) g := by
  rw [posAlg, map_mul, chain_ren, map_list_prod, List.map_map, List.map_map]
  congr 3
  funext x; exact ren_ren p x.1 _

/-- the chain `A` is the CSF with the closed steps `l` and the open steps `o` at the positions `X`, named by `p` -/
structure At (p : X → P) (l o : List (X × Step Q)) (A : List (P × Step Q)) (n : ℕ) : Prop where
  fit : Fit A n
  cr : AllCr A
  op : opens A = o.map (Prod.map p id)
  cl : (live A).Perm (l.map (Prod.map p id))

lemma At.st_eq (S : Fock F (P × Q)) {p : X → P} {l o : List (X × Step Q)} {A : List (P × Step Q)} {n g : ℕ}
    (h : At p l o A n) (hg : g < n) : S.st (chain A g) = S.st (ren (Prod.map p id) (posAlg l o g)) := by
  rw [drop_neutral S A n g h.fit h.cr hg, ren_posAlg, st, st, map_mul, mul_apply_eq_comp, ← h.op, ← st]
  exact S.prodN_perm (h.cl.map nfac) live_mem_Ev (S.st_W (chain_Cr h.cr.opens g))

/-- **The element depends on the pattern only, closed shells free.** The closed shells have no order: only their
coincidences with the shells of the other CSF count. -/
theorem same_pattern_closed (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) {p : X → P} {p' : X → P'}
    (h : ∀ x y, p x = p y ↔ p' x = p' y) {lA oA lB oB : List (X × Step Q)} {A B : List (P × Step Q)} {A' B' : List (P' × Step Q)}
    {n m g g' : ℕ} (hA : At p lA oA A n) (hB : At p lB oB B m) (hA' : At p' lA oA A' n) (hB' : At p' lB oB B' m)
    (hg : g < n) (hg' : g' < m) (f : K → X) (Z : Alg (K × Q)) :
    ⟪S.st (chain A g), S.ev (opAt (p ∘ f) Z) (S.st (chain B g'))⟫_ℂ =
      ⟪S'.st (chain A' g), S'.ev (opAt (p' ∘ f) Z) (S'.st (chain B' g'))⟫_ℂ := by
  rw [hA.st_eq S hg, hB.st_eq S hg', hA'.st_eq S' hg, hB'.st_eq S' hg', ← ren_opAt, ← ren_opAt]
  exact pattern_alg S S' h _ _ _
end PatternX

/-! ### B'. From the closed steps of a chain to `kw` -/
section Link
variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

lemma kw_append {ι : Type*} [DecidableEq ι] (S : Fock F ι) (l l' : List ι) (x : F) : S.kw (l ++ l') x = S.kw l (S.kw l' x) := by
  simp [kw]

lemma kw_smul {ι : Type*} [DecidableEq ι] (S : Fock F ι) (c : ℂ) (x : F) : ∀ l : List ι, S.kw l (c • x) = c • S.kw l x
  | [] => rfl
  | u :: l => by change S.cr u (S.kw l (c • x)) = c • S.cr u (S.kw l x); rw [kw_smul S c x l, map_smul]

/-- A closed shell is a number times the word of all its orbitals `w`. -/
lemma ev_filled (S : Fock F (P × Q)) {y : P × Step Q} {c : ℂ} {w : List Q} (h : y.2.X 0 = c • (w.map cre).prod) (x : F) :
    S.ev (nfac y) x = c • S.kw (w.map (Prod.mk y.1)) x := by
  rw [nfac, h, map_smul, map_smul, LinearMap.smul_apply, map_list_prod, List.map_map]
  congr 1
  clear h
  induction w with
  | nil => simp [kw]
  | cons q w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, Function.comp_apply, ren_cre, ev_cre]; rfl

/-- The closed shells `K` of a chain, filled on top of the rest. -/
theorem ev_core (S : Fock F (P × Q)) (c : P × Step Q → ℂ) (w : P × Step Q → List Q) : ∀ {K : List (P × Step Q)},
    (∀ y ∈ K, y.2.X 0 = c y • ((w y).map cre).prod) → ∀ x : F,
    S.ev (K.map nfac).prod x = (K.map c).prod • S.kw (K.flatMap fun y => (w y).map (Prod.mk y.1)) x
  | [], _, x => by simp [kw]
  | y :: K, h, x => by
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ev_core S c w (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      ev_filled S (h y List.mem_cons_self), List.flatMap_cons, kw_append, kw_smul, smul_smul, List.map_cons, List.prod_cons]

/-- The rest of the CSF has no orbital of the core shells `T`. -/
lemma posAlg_WT (S : Fock F (P × Q)) {T : Set P} {l o : List (P × Step Q)} (hl : ∀ y ∈ l, y.1 ∉ T ∧ y.2.X 0 ∈ Cr Q)
    (ho : ∀ y ∈ o, y.1 ∉ T) (co : AllCr o) (g : ℕ) : S.st (posAlg l o g) ∈ S.WT {u | u.1 ∉ T} := by
  rw [posAlg, st, map_mul, mul_apply_eq_comp]
  refine S.cr_WT (Subalgebra.list_prod_mem _ fun a ha => ?_) (S.chain_WT (T := Tᶜ) co ho g)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  exact ren_adj y.1 (hl y hy).2 fun q => (hl y hy).1
end Link
end Fock

/-! ### C. A table cut on the hole side -/
namespace Cut
namespace Tree
variable {I : Type*}

/-- the smallest number of electrons on the way, starting from `n` electrons, the ends included -/
def trough : Tree I → ℤ → ℤ
  | leaf d _, n => min n (n + d)
  | mul _ X Y, n => min (Y.trough n) (X.trough (n + Y.dn))

lemma trough_le_start : ∀ (T : Tree I) (n : ℤ), T.trough n ≤ n
  | leaf _ _, _ => min_le_left _ _
  | mul _ _ Y, n => (min_le_left _ _).trans (trough_le_start Y n)

/-- **Cutting from below**: if the way from `a` never has fewer than `M` electrons, the states with at least `M`
electrons give the element of the whole shell. -/
theorem val_cut_ge [Fintype I] {n : I → ℤ} (M : ℤ) : ∀ {T : Tree I}, T.Ok n → ∀ {b a}, M ≤ T.trough (n a) →
    T.val (fun r => M ≤ n r) b a = T.val (fun _ => True) b a
  | leaf _ _, _, _, _, _ => rfl
  | mul U X Y, h, b, a, hp => by
    rw [val, val]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hY := val_cut_ge M h.2 (b := r) (hp.trans (min_le_left _ _))
    rw [ite_eq_left trivial, hY]
    by_cases h0 : Y.val (fun _ => True) r a = 0
    · simp [h0]
    have hr := val_ne _ h.2 h0
    have hX : M ≤ X.trough (n r) := by rw [hr]; exact hp.trans (min_le_right _ _)
    rw [ite_eq_left (hX.trans (trough_le_start X _)), val_cut_ge M h.1 hX]
end Tree
variable {I : Type*} (C A : I → I → ℂ) (U V W : I → I → I → ℂ)

/-- The six products go at most 2 electrons below the smaller of the two ends. -/
theorem trough_six (n : ℤ) :
    (CA C A U).trough n = min n (n + (CA C A U).dn) - 1 ∧ (CC C U).trough n = min n (n + (CC C U).dn) ∧
    (AA A U).trough n = min n (n + (AA A U).dn) ∧ (CCA C A U V).trough n = min n (n + (CCA C A U V).dn) - 1 ∧
    (CAA C A U V).trough n = min n (n + (CAA C A U V).dn) - 1 ∧
    (CCAA C A U V W).trough n = min n (n + (CCAA C A U V W).dn) - 2 := by
  simp only [CA, CC, AA, CCA, CAA, CCAA, Tree.trough, Tree.dn]; omega
end Cut

/-! ### D. The counts of M96 -/
namespace Pat
/-- bra and ket exchanged -/
def tr (x : List Bool × List Bool × List (List Bool)) : List Bool × List Bool × List (List Bool) :=
  (x.2.1, x.1, (List.range x.2.1.length).map fun j => x.2.2.map fun r => r.getD j false)
theorem ly_sym : ((pats2 4).filter fun x => tr x = x).length = 9 := by decide +kernel
theorem ly_tr : ∀ x ∈ pats2 4, tr x ∈ pats2 4 ∧ tr (tr x) = x := by decide +kernel
end Pat
end CfpCar
