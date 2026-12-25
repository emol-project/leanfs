import LeanFS.CfpFock

/-!
# Symbolic orbitals: renaming the orbitals of a Fock space (hexpr R32, step 1)

The coefficients of a matrix element do not depend on the names of the orbitals: this is what the symbolic CI of
Liu and Yoshimine and of Mochizuki uses (`notes/PLAN_symbolic_20261217_ja.md`). Here the part that needs no shells.
Operators and states are written as expressions in the free algebra of the letters `(true, u)` (creation) and
`(false, u)` (annihilation), and evaluated on any `CfpCar.Fock`.

* `comap` : a Fock space pulled back along an injection of the orbitals is again a Fock space.
* `ev`, `ren` : the evaluation of an expression, and the renaming of its letters; `ev_ren`.
* `crw`, `anw`, `an_crw` : words of creation operators on the vacuum, and annihilation on them with integer
  coefficients that do not depend on the Fock space.
* `Same`, **`vev_unique`** : the vacuum expectation value of an expression is the same in every Fock space.
* **`vev_ren`**, **`me_ren`** : a matrix element `⟨A| O |B⟩` of expressions with renamed letters equals the one with
  the original letters, for any injection.
* `cr_anti` : creation operators anticommute on the span `W` of the creation words (from the relations alone).
* `Cr`, `Ev`, **`even_comm`** : an even polynomial of creation operators commutes with every polynomial of creation
  operators on `W` (a closed shell passes the other shells without a sign).
-/

open scoped InnerProductSpace ComplexConjugate
namespace CfpCar
namespace Fock
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

/-- renaming of the orbitals by an injection -/
def comap (S : Fock F ι) (σ : ι' → ι) (hσ : Function.Injective σ) : Fock F ι' where
  cr u := S.cr (σ u)
  an u := S.an (σ u)
  vac := S.vac
  adj u := S.adj (σ u)
  car u v x := by rw [S.car]; simp [hσ.eq_iff]
  vac_an u := S.vac_an (σ u)
  vac_norm := S.vac_norm

abbrev Alg (ι : Type*) := FreeAlgebra ℂ (Bool × ι)

/-- `(true, u)` is creation, `(false, u)` annihilation -/
noncomputable def ev (S : Fock F ι) : Alg ι →ₐ[ℂ] Module.End ℂ F :=
  FreeAlgebra.lift ℂ fun p => if p.1 then S.cr p.2 else S.an p.2

noncomputable def ren (σ : ι' → ι) : Alg ι' →ₐ[ℂ] Alg ι :=
  FreeAlgebra.lift ℂ fun p => FreeAlgebra.ι ℂ (p.1, σ p.2)

theorem ev_ren (S : Fock F ι) (σ : ι' → ι) (hσ : Function.Injective σ) (P : Alg ι') :
    S.ev (ren σ P) = (S.comap σ hσ).ev P := by
  have : (S.ev).comp (ren σ) = (S.comap σ hσ).ev := by
    apply FreeAlgebra.hom_ext
    funext p
    simp [ev, ren, comap]
  exact DFunLike.congr_fun this P

/-- creation words on the vacuum -/
def crw (S : Fock F ι) : List ι → F
  | [] => S.vac
  | u :: l => S.cr u (crw S l)

/-- annihilation on a creation word, with coefficients that do not depend on `S` -/
def anw (v : ι) : List ι → List (ℤ × List ι)
  | [] => []
  | u :: l => (if u = v then [(1, l)] else []) ++ (anw v l).map fun p => (-p.1, u :: p.2)

def comb (S : Fock F ι) (L : List (ℂ × List ι)) : F := (L.map fun p => p.1 • S.crw p.2).sum

lemma an_crw (S : Fock F ι) (v : ι) : ∀ l, S.an v (S.crw l) = ((anw v l).map fun p => (p.1 : ℂ) • S.crw p.2).sum
  | [] => by simp [crw, anw, S.vac_an]
  | u :: l => by
    have h := eq_sub_of_add_eq (S.car u v (S.crw l))
    rw [crw, h, an_crw S v l, map_list_sum]
    simp only [anw, List.map_append, List.sum_append, List.map_map]
    have e : (List.map ((fun p : ℤ × List ι => (p.1 : ℂ) • S.crw p.2) ∘ fun p => (-p.1, u :: p.2)) (anw v l)).sum
        = -(List.map (⇑(S.cr u) ∘ fun p : ℤ × List ι => (p.1 : ℂ) • S.crw p.2) (anw v l)).sum := by
      induction anw v l with
      | nil => simp
      | cons q L ih =>
        simp only [List.map_cons, List.sum_cons, ih, Function.comp_apply, crw, map_smul]
        push_cast
        rw [neg_smul, neg_add]
    rw [e]
    split_ifs <;> simp [sub_eq_add_neg]

lemma anw_length (v : ι) : ∀ l, ∀ p ∈ anw v l, p.2.length + 1 = l.length
  | [], p, h => by simp [anw] at h
  | u :: l, p, h => by
    simp only [anw, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨q, hq, rfl⟩
    · split_ifs at h
      · simp only [List.mem_singleton] at h; subst h; rfl
      · simp at h
    · simp [anw_length v l q hq]

/-- two vectors with the same coefficients in two Fock spaces -/
def Same (S : Fock F ι) (S' : Fock F' ι) (x : F) (y : F') : Prop :=
  (x, y) ∈ Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l))

lemma same_op (S : Fock F ι) (S' : Fock F' ι) (p : Bool × ι) {x : F} {y : F'} (h : Same S S' x y) :
    Same S S' (S.ev (FreeAlgebra.ι ℂ p) x) (S'.ev (FreeAlgebra.ι ℂ p) y) := by
  let f : F × F' →ₗ[ℂ] F × F' := (S.ev (FreeAlgebra.ι ℂ p)).prodMap (S'.ev (FreeAlgebra.ι ℂ p))
  have : Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l)) ≤
      (Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l))).comap f := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨b, u⟩ := p
    cases b
    · change (S.ev _ (S.crw l), S'.ev _ (S'.crw l)) ∈ Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l))
      simp only [ev, FreeAlgebra.lift_ι_apply, Bool.false_eq_true, ite_false, an_crw]
      induction anw u l with
      | nil => exact Submodule.zero_mem _
      | cons q L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Submodule.add_mem _ (Submodule.smul_mem _ (q.1 : ℂ) (Submodule.subset_span (s := Set.range fun l => (S.crw l, S'.crw l)) ⟨q.2, rfl⟩)) ih
    · refine Submodule.subset_span ⟨u :: l, ?_⟩
      simp [f, ev, crw]
  exact this h

lemma same_ev (S : Fock F ι) (S' : Fock F' ι) (P : Alg ι) : ∀ {x : F} {y : F'}, Same S S' x y →
    Same S S' (S.ev P x) (S'.ev P y) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => 
    intro x y h
    have := Submodule.smul_mem _ c h
    rw [AlgHom.commutes, AlgHom.commutes]
    exact this
  | grade1 p => exact fun h => same_op S S' p h
  | mul a b ha hb => intro x y h; rw [map_mul, map_mul]; exact ha (hb h)
  | add a b ha hb => intro x y h; rw [map_add, map_add]; exact Submodule.add_mem _ (ha h) (hb h)

lemma same_vac {S : Fock F ι} {S' : Fock F' ι} {x : F} {y : F'} (h : Same S S' x y) :
    ⟪S.vac, x⟫_ℂ = ⟪S'.vac, y⟫_ℂ := by
  let g : F × F' →ₗ[ℂ] ℂ := (innerₛₗ ℂ S.vac).comp (LinearMap.fst ℂ F F') - (innerₛₗ ℂ S'.vac).comp (LinearMap.snd ℂ F F')
  have : Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l)) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases l with
    | nil =>
      change ⟪S.vac, S.vac⟫_ℂ - ⟪S'.vac, S'.vac⟫_ℂ = 0
      rw [S.vac_norm, S'.vac_norm, sub_self]
    | cons u l =>
      have h1 : ⟪S.vac, S.cr u (S.crw l)⟫_ℂ = 0 := by rw [← inner_conj_symm, S.adj, S.vac_an]; simp
      have h2 : ⟪S'.vac, S'.cr u (S'.crw l)⟫_ℂ = 0 := by rw [← inner_conj_symm, S'.adj, S'.vac_an]; simp
      simp [g, crw, h1, h2]
  simpa [g, sub_eq_zero] using this h

/-- **The vacuum expectation value does not depend on the Fock space.** -/
theorem vev_unique (S : Fock F ι) (S' : Fock F' ι) (P : Alg ι) :
    ⟪S.vac, S.ev P S.vac⟫_ℂ = ⟪S'.vac, S'.ev P S'.vac⟫_ℂ :=
  same_vac (same_ev S S' P (Submodule.subset_span ⟨[], rfl⟩))

/-- **Renaming**: from the symbolic orbitals `ι'` to the actual ones `ι`, by any injection. -/
theorem vev_ren (S : Fock F ι) (S' : Fock F' ι') (σ : ι' → ι) (hσ : Function.Injective σ) (P : Alg ι') :
    ⟪S.vac, S.ev (ren σ P) S.vac⟫_ℂ = ⟪S'.vac, S'.ev P S'.vac⟫_ℂ := by
  rw [S.ev_ren σ hσ]
  exact vev_unique (S.comap σ hσ) S' P

/-- words of creators killed by everything: the creators anticommute on the states -/
theorem cr_anti (S : Fock F ι) (u v : ι) (l : List ι) :
    S.cr u (S.cr v (S.crw l)) + S.cr v (S.cr u (S.crw l)) = 0 := by
  have key : ∀ (w : ι) (x : F), S.an w (S.cr u (S.cr v x) + S.cr v (S.cr u x)) =
      S.cr u (S.cr v (S.an w x)) + S.cr v (S.cr u (S.an w x)) := by
    intro w x
    have c := fun a y => eq_sub_of_add_eq (S.car a w y)
    simp only [map_add, c, map_sub]
    split_ifs <;> (try simp only [map_zero]) <;> abel
  have self_zero : ∀ l : List ι, (∀ w, S.an w (S.cr u (S.cr v (S.crw l)) + S.cr v (S.cr u (S.crw l))) = 0) →
      S.cr u (S.cr v (S.crw l)) + S.cr v (S.cr u (S.crw l)) = 0 := by
    intro l h
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rewrite 1 [inner_add_left]
    rw [S.adj, S.adj, S.adj, S.adj, h, h]
    simp
  have gen : ∀ n, ∀ l : List ι, l.length = n → S.cr u (S.cr v (S.crw l)) + S.cr v (S.cr u (S.crw l)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro l hl
      exact self_zero l (fun w => by
        rw [List.eq_nil_of_length_eq_zero hl, key, crw, S.vac_an]; simp)
    | succ n ih =>
      intro l hl
      refine self_zero l fun w => ?_
      rw [key, an_crw]
      have hm := anw_length w l
      generalize anw w l = M at hm
      induction M with
      | nil => simp
      | cons q L ihL =>
        simp only [List.map_cons, List.sum_cons, map_add, map_smul]
        have h1 := ih q.2 (by have := hm q List.mem_cons_self; omega)
        have h2 := ihL fun p hp => hm p (List.mem_cons_of_mem _ hp)
        calc _ = (q.1 : ℂ) • (S.cr u (S.cr v (S.crw q.2)) + S.cr v (S.cr u (S.crw q.2))) +
            (S.cr u (S.cr v (List.map (fun p => (p.1 : ℂ) • S.crw p.2) L).sum) +
              S.cr v (S.cr u (List.map (fun p => (p.1 : ℂ) • S.crw p.2) L).sum)) := by rw [smul_add]; abel
          _ = 0 := by rw [h1, h2, smul_zero, add_zero]
  exact gen _ l rfl

lemma same_crw_inner (S : Fock F ι) (S' : Fock F' ι) : ∀ (l : List ι) {x : F} {y : F'}, Same S S' x y →
    ⟪S.crw l, x⟫_ℂ = ⟪S'.crw l, y⟫_ℂ
  | [], _, _, h => same_vac h
  | u :: l, x, y, h => by
    have h' := same_op S S' (false, u) h
    simp only [ev, FreeAlgebra.lift_ι_apply, Bool.false_eq_true, ite_false] at h'
    rw [crw, crw, S.adj, S'.adj]
    exact same_crw_inner S S' l h'

lemma same_inner {S : Fock F ι} {S' : Fock F' ι} {x x' : F} {y y' : F'} (h : Same S S' x y) (h' : Same S S' x' y') :
    ⟪x, x'⟫_ℂ = ⟪y, y'⟫_ℂ := by
  have key : ∀ z ∈ Submodule.span ℂ (Set.range fun l => (S.crw l, S'.crw l)), ⟪z.1, x'⟫_ℂ = ⟪z.2, y'⟫_ℂ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨l, rfl⟩ := hz; exact same_crw_inner S S' l h'
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, ha, hb]
    | smul c a _ ha => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, ha]
  exact key _ h

/-- the state of a polynomial -/
noncomputable def st (S : Fock F ι) (P : Alg ι) : F := S.ev P S.vac

lemma same_st (S : Fock F ι) (S' : Fock F' ι) (P : Alg ι) : Same S S' (S.st P) (S'.st P) :=
  same_ev S S' P (Submodule.subset_span (s := Set.range fun l => (S.crw l, S'.crw l)) ⟨[], rfl⟩)

/-- **Matrix elements under a renaming.** -/
theorem me_ren (S : Fock F ι) (S' : Fock F' ι') (σ : ι' → ι) (hσ : Function.Injective σ) (A O B : Alg ι') :
    ⟪S.st (ren σ A), S.ev (ren σ O) (S.st (ren σ B))⟫_ℂ = ⟪S'.st A, S'.ev O (S'.st B)⟫_ℂ := by
  simp only [st, S.ev_ren σ hσ]
  exact same_inner (same_st (S.comap σ hσ) S' A) (same_ev _ _ O (same_st (S.comap σ hσ) S' B))

/-- a creator -/
noncomputable def cre (u : ι) : Alg ι := FreeAlgebra.ι ℂ (true, u)
/-- polynomials of creators -/
noncomputable def Cr (ι : Type*) : Subalgebra ℂ (Alg ι) := Algebra.adjoin ℂ (Set.range cre)
/-- even polynomials of creators -/
noncomputable def Ev (ι : Type*) : Subalgebra ℂ (Alg ι) := Algebra.adjoin ℂ (Set.range fun p : ι × ι => cre p.1 * cre p.2)

/-- the span of the creation words -/
def W (S : Fock F ι) : Submodule ℂ F := Submodule.span ℂ (Set.range S.crw)

lemma ev_cre (S : Fock F ι) (u : ι) : S.ev (cre u) = S.cr u := by simp [ev, cre]

lemma cr_W (S : Fock F ι) (u : ι) {x : F} (h : x ∈ S.W) : S.cr u x ∈ S.W := by
  have : S.W ≤ S.W.comap (S.cr u) := by
    rw [W, Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨u :: l, rfl⟩
  exact this h

lemma cr_anti_W (S : Fock F ι) (u v : ι) {x : F} (h : x ∈ S.W) : S.cr u (S.cr v x) = -S.cr v (S.cr u x) := by
  have : S.W ≤ LinearMap.ker (S.cr u ∘ₗ S.cr v + S.cr v ∘ₗ S.cr u) := by
    rw [W, Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact S.cr_anti u v l
  exact eq_neg_of_add_eq_zero_left (this h)

lemma Cr_W (S : Fock F ι) {P : Alg ι} (hP : P ∈ Cr ι) : ∀ {x : F}, x ∈ S.W → S.ev P x ∈ S.W := by
  induction hP using Algebra.adjoin_induction with
  | mem P h => obtain ⟨u, rfl⟩ := h; intro x hx; rw [ev_cre]; exact S.cr_W u hx
  | algebraMap c => intro x hx; rw [AlgHom.commutes]; exact Submodule.smul_mem _ c hx
  | add a b _ _ ha hb => intro x hx; rw [map_add]; exact Submodule.add_mem _ (ha hx) (hb hx)
  | mul a b _ _ ha hb => intro x hx; rw [map_mul]; exact ha (hb hx)

/-- **An even polynomial of creators commutes with every polynomial of creators** on the states. -/
theorem even_comm (S : Fock F ι) {E P : Alg ι} (hE : E ∈ Ev ι) (hP : P ∈ Cr ι) :
    ∀ {x : F}, x ∈ S.W → S.ev E (S.ev P x) = S.ev P (S.ev E x) := by
  have hEC : Ev ι ≤ Cr ι := Algebra.adjoin_le (by
    rintro _ ⟨p, rfl⟩
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  induction hP using Algebra.adjoin_induction with
  | mem P h =>
    obtain ⟨w, rfl⟩ := h
    induction hE using Algebra.adjoin_induction with
    | mem E h =>
      obtain ⟨⟨u, v⟩, rfl⟩ := h
      intro x hx
      simp only [map_mul, mul_apply_eq_comp, ev_cre]
      rw [S.cr_anti_W v w hx, map_neg, S.cr_anti_W u w (S.cr_W v hx), neg_neg]
    | algebraMap c => intro x hx; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    | add a b _ _ ha hb => intro x hx; simp only [map_add, LinearMap.add_apply, ha hx, hb hx]
    | mul a b ha' hb' ha hb =>
      intro x hx
      simp only [map_mul, mul_apply_eq_comp]
      rw [hb hx, ha (S.Cr_W (hEC hb') hx)]
  | algebraMap c => intro x hx; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | add a b _ _ ha hb => intro x hx; simp only [map_add, LinearMap.add_apply, ha hx, hb hx]
  | mul a b _ hb' ha hb =>
    intro x hx
    simp only [map_mul, mul_apply_eq_comp]
    rw [ha (S.Cr_W hb' hx), hb hx]

end Fock
end CfpCar
