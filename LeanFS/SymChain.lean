import LeanFS.SymFock

/-!
# Symbolic orbitals: renaming the shells of two CSFs (hexpr R32, step 2)

A CSF is a chain of steps, one per shell, the newest shell first (`chain`, from the trial
`notes/proto/symbolic/SymTrial.lean`). This file proves the main theorem of `notes/PLAN_symbolic_20261217_ja.md`
(section 1), which makes section 8 of `docs/SHELL_ENGINE.md` a theorem, with a weaker condition:

> if a renaming `π` of the shells is injective and keeps the order of the open shells of the bra and, separately,
> the order of the open shells of the ket, then every matrix element `⟨A'| O' |B'⟩` of the renamed CSFs and the
> renamed operator equals `⟨A| O |B⟩`.

Closed and empty shells (`Step.Neutral`) may go anywhere; empty shells may be added or dropped. The operator `O` and
the components `g`, `g'` of bra and ket are arbitrary, so the theorem holds for operators with a rank as well.

* `Fit`, `AllCr` : the components fit together; every step is a polynomial of creators.
* `opens`, `live`, `prodN` : the open steps, the closed (not empty) steps, and the product of the closed shells.
* **`drop_neutral`** : the state of a chain is the product of its closed shells applied to the chain of its open steps.
* **`prodN_perm`** : the closed shells may be taken in any order.
* **`coef_rename`** : the main theorem, with the open steps given as lists.
* **`coef_rename_sorted`** : the same for chains sorted by shell, from a renaming that is strictly monotone on the open
  shells of each CSF.
-/

open scoped InnerProductSpace
namespace CfpCar
namespace Fock
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

section Sub
variable {ι ι' : Type*}

lemma ev_le_cr (ι : Type*) : Ev ι ≤ Cr ι := Algebra.adjoin_le (by
  rintro _ ⟨p, rfl⟩
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))

lemma ren_cre (σ : ι' → ι) (u : ι') : ren σ (cre u) = cre (σ u) := by simp [ren, cre]

lemma ren_Cr (σ : ι' → ι) {X : Alg ι'} (h : X ∈ Cr ι') : ren σ X ∈ Cr ι := by
  have : (Cr ι').map (ren σ) ≤ Cr ι := by
    rw [Cr, AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨σ u, (ren_cre σ u).symm⟩
  exact this (Subalgebra.mem_map.2 ⟨X, h, rfl⟩)

lemma ren_Ev (σ : ι' → ι) {X : Alg ι'} (h : X ∈ Ev ι') : ren σ X ∈ Ev ι := by
  have : (Ev ι').map (ren σ) ≤ Ev ι := by
    rw [Ev, AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(σ u, σ v), by simp [ren_cre]⟩
  exact this (Subalgebra.mem_map.2 ⟨X, h, rfl⟩)

variable [DecidableEq ι]

lemma vac_W (S : Fock F ι) : S.vac ∈ S.W := Submodule.subset_span ⟨[], rfl⟩

lemma st_W (S : Fock F ι) {X : Alg ι} (h : X ∈ Cr ι) : S.st X ∈ S.W := S.Cr_W h S.vac_W

/-- **Closed shells in any order.** -/
theorem prodN_perm (S : Fock F ι) {l₁ l₂ : List (Alg ι)} (hp : l₁.Perm l₂) :
    (∀ a ∈ l₁, a ∈ Ev ι) → ∀ {x : F}, x ∈ S.W → S.ev l₁.prod x = S.ev l₂.prod x := by
  induction hp with
  | nil => intro _ x _; rfl
  | cons a _ ih =>
    intro h x hx
    simp only [List.prod_cons, map_mul, mul_apply_eq_comp]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hx]
  | swap a b l =>
    intro h x hx
    have hl : l.prod ∈ Cr ι := ev_le_cr ι (Subalgebra.list_prod_mem _ fun c hc =>
      h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
    simp only [List.prod_cons, map_mul, mul_apply_eq_comp]
    exact S.even_comm (h b (by simp)) (ev_le_cr ι (h a (by simp))) (S.Cr_W hl hx)
  | trans h₁ _ ih₁ ih₂ =>
    intro h x hx
    rw [ih₁ h hx, ih₂ (fun b hb => h b (h₁.mem_iff.2 hb)) hx]
end Sub

/-! ### Chains -/
section Chain
variable {P P' Q : Type*}

/-- A step: the state of a shell as polynomials `X i` in the orbitals `Q` of one shell, and the numbers of its coupling. -/
structure Step (Q : Type*) where
  nx : ℕ
  ny : ℕ
  X : ℕ → Alg Q
  B : ℕ → ℕ → ℕ → ℂ

/-- **The CSF as a polynomial**: the newest shell first in the list. -/
noncomputable def chain : List (P × Step Q) → ℕ → Alg (P × Q)
  | [], g => if g = 0 then 1 else 0
  | (p, s) :: l, g => ∑ i ∈ Finset.range s.nx, ∑ j ∈ Finset.range s.ny,
      s.B i j g • (ren (Prod.mk p) (s.X i) * chain l j)

lemma ren_ren (π : P' → P) (p : P') (X : Alg Q) :
    ren (Prod.map π id) (ren (Prod.mk p) X) = ren (Prod.mk (π p)) X := by
  have : (ren (Prod.map π (id : Q → Q))).comp (ren (Prod.mk p)) = ren (Prod.mk (π p)) := by
    apply FreeAlgebra.hom_ext; funext q; simp [ren]
  exact DFunLike.congr_fun this X

/-- **Renaming the shells of a CSF.** -/
theorem chain_ren (π : P' → P) : ∀ (l : List (P' × Step Q)) (g : ℕ),
    ren (Prod.map π id) (chain l g) = chain (l.map (Prod.map π id)) g
  | [], g => by simp only [chain, List.map_nil]; split_ifs <;> simp
  | (p, s) :: l, g => by
    simp only [chain, List.map_cons, Prod.map_apply, id, map_sum, map_smul, map_mul, ren_ren, chain_ren π l]

/-- A closed or empty shell: one component, even, its coupling is `1`. -/
structure Step.Neutral (s : Step Q) : Prop where
  nx : s.nx = 1
  even : s.X 0 ∈ Ev Q
  B : ∀ j g, s.B 0 j g = if j = g then 1 else 0

lemma chain_neutral {p : P} {s : Step Q} (h : s.Neutral) (l : List (P × Step Q)) {g : ℕ} (hg : g < s.ny) :
    chain ((p, s) :: l) g = ren (Prod.mk p) (s.X 0) * chain l g := by
  simp [chain, h.nx, h.B, hg]

/-- The components fit: a closed shell passes the component of the shells below it unchanged. -/
def Fit : List (P × Step Q) → ℕ → Prop
  | [], _ => True
  | (_, s) :: l, n => Fit l s.ny ∧ (s.Neutral → n = s.ny)

/-- Every component of every step is a polynomial of creators. -/
def AllCr (L : List (P × Step Q)) : Prop := ∀ x ∈ L, ∀ i < x.2.nx, x.2.X i ∈ Cr Q

open Classical in
/-- The open steps. -/
noncomputable def opens (L : List (P × Step Q)) : List (P × Step Q) := L.filter fun x => ¬ x.2.Neutral

open Classical in
/-- The closed steps that are not empty. -/
noncomputable def live (L : List (P × Step Q)) : List (P × Step Q) := L.filter fun x => x.2.Neutral ∧ x.2.X 0 ≠ 1

/-- The factor of one closed shell. -/
noncomputable def nfac (x : P × Step Q) : Alg (P × Q) := ren (Prod.mk x.1) (x.2.X 0)

/-- The product of the closed shells, the newest first. -/
noncomputable def prodN (L : List (P × Step Q)) : Alg (P × Q) := ((live L).map nfac).prod

lemma opens_cons_neutral {x : P × Step Q} (h : x.2.Neutral) (l : List (P × Step Q)) :
    opens (x :: l) = opens l := by simp [opens, h]

lemma opens_cons_open {x : P × Step Q} (h : ¬ x.2.Neutral) (l : List (P × Step Q)) :
    opens (x :: l) = x :: opens l := by simp [opens, h]

lemma prodN_cons_open {x : P × Step Q} (h : ¬ x.2.Neutral) (l : List (P × Step Q)) :
    prodN (x :: l) = prodN l := by simp [prodN, live, h]

lemma prodN_cons_neutral {x : P × Step Q} (h : x.2.Neutral) (l : List (P × Step Q)) :
    prodN (x :: l) = nfac x * prodN l := by
  by_cases h1 : x.2.X 0 = 1
  · simp [prodN, live, h, h1, nfac]
  · simp [prodN, live, h, h1]

lemma live_mem_Ev {L : List (P × Step Q)} : ∀ a ∈ (live L).map nfac, a ∈ Ev (P × Q) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  have := (List.mem_filter.1 hx).2
  simp only [decide_eq_true_eq] at this
  exact ren_Ev _ this.1.even

lemma prodN_Ev (L : List (P × Step Q)) : prodN L ∈ Ev (P × Q) := Subalgebra.list_prod_mem _ live_mem_Ev

lemma AllCr.tail {x : P × Step Q} {l : List (P × Step Q)} (h : AllCr (x :: l)) : AllCr l :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma AllCr.opens {L : List (P × Step Q)} (h : AllCr L) : AllCr (opens L) :=
  fun y hy => h y (List.mem_filter.1 hy).1

lemma chain_Cr : ∀ {L : List (P × Step Q)}, AllCr L → ∀ g, chain L g ∈ Cr (P × Q)
  | [], _, g => by simp only [chain]; split_ifs <;> simp
  | (p, s) :: l, h, g => by
    simp only [chain]
    refine Subalgebra.sum_mem _ fun i hi => Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.mul_mem _ (ren_Cr _ (h _ List.mem_cons_self i (Finset.mem_range.1 hi))) (chain_Cr h.tail j)

variable [DecidableEq P] [DecidableEq P'] [DecidableEq Q]

/-- **The closed shells come out of a chain.** -/
theorem drop_neutral (S : Fock F (P × Q)) : ∀ (L : List (P × Step Q)) (n g : ℕ), Fit L n → AllCr L → g < n →
    S.st (chain L g) = S.ev (prodN L) (S.st (chain (opens L) g))
  | [], _, g, _, _, _ => by simp [prodN, live, opens]
  | (p, s) :: l, n, g, hf, hc, hg => by
    by_cases hN : s.Neutral
    · have hny : g < s.ny := hf.2 hN ▸ hg
      rw [chain_neutral hN l hny, opens_cons_neutral (x := (p, s)) hN, prodN_cons_neutral (x := (p, s)) hN]
      simp only [st, map_mul, mul_apply_eq_comp]
      rw [← st, drop_neutral S l s.ny g hf.1 hc.tail hny]
      rfl
    · rw [opens_cons_open (x := (p, s)) hN, prodN_cons_open (x := (p, s)) hN]
      simp only [chain, st, map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      congr 1
      have e := drop_neutral S l s.ny j hf.1 hc.tail (Finset.mem_range.1 hj)
      simp only [st] at e
      rw [e]
      exact S.even_comm (prodN_Ev l)
        (ren_Cr _ (hc _ List.mem_cons_self i (Finset.mem_range.1 hi)))
        (S.st_W (chain_Cr hc.tail.opens j)) |>.symm

/-- Two chains with the same open steps and the same closed shells (in any order, empty shells ignored) give the same
state. -/
theorem st_eq (S : Fock F (P × Q)) {L L' : List (P × Step Q)} {n g : ℕ} (hf : Fit L n) (hf' : Fit L' n)
    (hc : AllCr L) (hc' : AllCr L') (hg : g < n) (ho : opens L' = opens L) (hl : (live L').Perm (live L)) :
    S.st (chain L' g) = S.st (chain L g) := by
  rw [drop_neutral S L' n g hf' hc' hg, drop_neutral S L n g hf hc hg, ho]
  exact S.prodN_perm (hl.map nfac) live_mem_Ev (S.st_W (chain_Cr hc.opens g))

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma fit_map (π : P' → P) : ∀ (L : List (P' × Step Q)) (n : ℕ), Fit (L.map (Prod.map π id)) n ↔ Fit L n
  | [], _ => by simp [Fit]
  | (p, s) :: l, n => by simp [Fit, fit_map π l]

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma AllCr.map {L : List (P' × Step Q)} (h : AllCr L) (π : P' → P) : AllCr (L.map (Prod.map π id)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact h x hx

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma opens_map (π : P' → P) (L : List (P' × Step Q)) :
    opens (L.map (Prod.map π id)) = (opens L).map (Prod.map π id) := by
  simp only [opens, List.filter_map]; rfl

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma live_map (π : P' → P) (L : List (P' × Step Q)) :
    live (L.map (Prod.map π id)) = (live L).map (Prod.map π id) := by
  simp only [live, List.filter_map]; rfl

/-- **The main theorem.** Bra `A` and ket `B` on the symbolic shells `P'`, renamed by an injection `π` into the shells
`P`: the CSFs `A'`, `B'` have the renamed open steps in the same order, and the renamed closed shells in any order
(empty shells added or dropped freely). Then every matrix element is the same, for every operator. -/
theorem coef_rename (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) (π : P' → P) (hπ : Function.Injective π)
    {A B : List (P' × Step Q)} {A' B' : List (P × Step Q)} {n m g g' : ℕ}
    (hA : Fit A n) (hA' : Fit A' n) (hB : Fit B m) (hB' : Fit B' m) (hg : g < n) (hg' : g' < m)
    (cA : AllCr A) (cA' : AllCr A') (cB : AllCr B) (cB' : AllCr B')
    (oA : opens A' = (opens A).map (Prod.map π id)) (oB : opens B' = (opens B).map (Prod.map π id))
    (lA : (live A').Perm ((live A).map (Prod.map π id))) (lB : (live B').Perm ((live B).map (Prod.map π id)))
    (O : Alg (P' × Q)) :
    ⟪S.st (chain A' g), S.ev (ren (Prod.map π id) O) (S.st (chain B' g'))⟫_ℂ =
      ⟪S'.st (chain A g), S'.ev O (S'.st (chain B g'))⟫_ℂ := by
  have hσ : Function.Injective (Prod.map π (id : Q → Q)) := hπ.prodMap Function.injective_id
  rw [← me_ren S S' _ hσ, chain_ren, chain_ren,
    st_eq S ((fit_map π A n).2 hA) hA' (cA.map π) cA' hg (by rw [oA, opens_map]) (by rw [live_map]; exact lA),
    st_eq S ((fit_map π B m).2 hB) hB' (cB.map π) cB' hg' (by rw [oB, opens_map]) (by rw [live_map]; exact lB)]

/-! ### Chains sorted by shell -/

/-- The steps that are not empty. -/
noncomputable def full (L : List (P × Step Q)) : List (P × Step Q) := by
  classical exact L.filter fun x => ¬ (x.2.Neutral ∧ x.2.X 0 = 1)

omit [DecidableEq P] [DecidableEq Q] in
lemma opens_full (L : List (P × Step Q)) : opens (full L) = opens L := by
  classical
  simp only [opens, full, List.filter_filter]
  congr 1; funext x; by_cases h : x.2.Neutral <;> simp [h]

omit [DecidableEq P] [DecidableEq Q] in
lemma live_full (L : List (P × Step Q)) : live (full L) = live L := by
  classical
  simp only [live, full, List.filter_filter]
  congr 1; funext x; by_cases h : x.2.Neutral <;> by_cases h1 : x.2.X 0 = 1 <;> simp [h, h1]

omit [DecidableEq P] [DecidableEq P'] [DecidableEq Q] in
lemma full_map (π : P' → P) (L : List (P' × Step Q)) :
    full (L.map (Prod.map π id)) = (full L).map (Prod.map π id) := by
  simp only [full, List.filter_map]; rfl

omit [DecidableEq P] [DecidableEq Q] in
/-- Two lists, both strictly decreasing in the shell, that are permutations of each other are equal. -/
lemma eq_of_perm_desc [LinearOrder P] {l₁ l₂ : List (P × Step Q)} (h₁ : l₁.Pairwise fun a b => b.1 < a.1)
    (h₂ : l₂.Pairwise fun a b => b.1 < a.1) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _)) h₁ h₂

/-- **The main theorem for CSFs sorted by shell** (newest = highest first). `A'` holds the renamed steps of `A`, up to
empty shells (`full`); `π` is strictly monotone on the open shells of `A` and, separately, on those of `B`. -/
theorem coef_rename_sorted [LinearOrder P] [LinearOrder P'] (S : Fock F (P × Q)) (S' : Fock F' (P' × Q))
    (π : P' → P) (hπ : Function.Injective π)
    {A B : List (P' × Step Q)} {A' B' : List (P × Step Q)} {n m g g' : ℕ}
    (hA : Fit A n) (hA' : Fit A' n) (hB : Fit B m) (hB' : Fit B' m) (hg : g < n) (hg' : g' < m)
    (cA : AllCr A) (cA' : AllCr A') (cB : AllCr B) (cB' : AllCr B')
    (sA : A.Pairwise fun a b => b.1 < a.1) (sA' : A'.Pairwise fun a b => b.1 < a.1)
    (sB : B.Pairwise fun a b => b.1 < a.1) (sB' : B'.Pairwise fun a b => b.1 < a.1)
    (mA : ∀ x ∈ opens A, ∀ y ∈ opens A, x.1 < y.1 → π x.1 < π y.1)
    (mB : ∀ x ∈ opens B, ∀ y ∈ opens B, x.1 < y.1 → π x.1 < π y.1)
    (pA : (full A').Perm ((full A).map (Prod.map π id))) (pB : (full B').Perm ((full B).map (Prod.map π id)))
    (O : Alg (P' × Q)) :
    ⟪S.st (chain A' g), S.ev (ren (Prod.map π id) O) (S.st (chain B' g'))⟫_ℂ =
      ⟪S'.st (chain A g), S'.ev O (S'.st (chain B g'))⟫_ℂ := by
  have key : ∀ {C : List (P' × Step Q)} {C' : List (P × Step Q)}, (C.Pairwise fun a b => b.1 < a.1) →
      (C'.Pairwise fun a b => b.1 < a.1) → (∀ x ∈ opens C, ∀ y ∈ opens C, x.1 < y.1 → π x.1 < π y.1) →
      (full C').Perm ((full C).map (Prod.map π id)) →
      opens C' = (opens C).map (Prod.map π id) ∧ (live C').Perm ((live C).map (Prod.map π id)) := by
    intro C C' s s' mo p
    have po : (opens C').Perm ((opens C).map (Prod.map π id)) := by
      rw [← opens_full C', ← opens_full C, ← opens_map]
      exact p.filter _
    refine ⟨eq_of_perm_desc (s'.sublist List.filter_sublist) ?_ po, ?_⟩
    · rw [List.pairwise_map]
      exact (s.sublist List.filter_sublist).imp_of_mem fun hx hy h => mo _ hy _ hx h
    · rw [← live_full C', ← live_full C, ← live_map]
      exact p.filter _
  obtain ⟨oA, lA⟩ := key sA sA' mA pA
  obtain ⟨oB, lB⟩ := key sB sB' mB pB
  exact coef_rename S S' π hπ hA hA' hB hB' hg hg' cA cA' cB cB' oA oB lA lB O
end Chain
end Fock
end CfpCar
