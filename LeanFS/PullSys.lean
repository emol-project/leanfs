import LeanFS.NineMult
import LeanFS.NinePath
import LeanFS.LSCoupling

/-!
# Isomorphic groups: the systems of couplings, the 6-Γ and the 9-Γ carry over (stage 170, K1)

A surjective homomorphism `f : G' → G` compatible with the antilinear parts (`a (f g) = a' g`), in particular an
isomorphism of groups with time reversal, pulls the channels back (`LS.pull`); the couplings are the same linear maps
(`LS.pullD`). So the point groups `C_nv ≅ D_n`, `D_nd ≅ D_2n`, `D_nh ≅ D_2n` (odd `n`), `T_d ≅ O` (and their double
groups, as the inversion does not act on the spin) have the same 6-Γ and 9-Γ.

* `comm_pull_iff`, `irr_pull`, **`distinct_pull`** : intertwiners, irreducibility and inequivalence are the same.
* **`Sys.pull`**, **`MSys.pull`** : the system of couplings seen through `f`.
* `Sys.pull_isRecL`, `pull_isRecR`, `pull_isRecW`, `pull_isSwap`, `MSys.pull_isRecL`, `MSys.pull_isRecW`,
  `MSys.pull_isSwap` : **the recoupling numbers (6-Γ) are the same**;
* **`Sys.pull_nine`**, **`MSys.pull_nine`**, `Sys.pull_exchange` : **so are the 9-Γ** and the exchanges (gauge matrices).
-/

open TensorProduct

namespace Corep

variable {G G' : Type*} [Group G] [Group G'] {a : G → Bool} {a' : G' → Bool} (f : G' →* G)
  (h : ∀ g, a (f g) = a' g) (hs : Function.Surjective f)
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

lemma pull_op (ρ : Cor a E) (g : G') (v : E) : (LS.pull f h ρ).op g v = ρ.op (f g) v := rfl

include hs in
/-- **The intertwiners are the same.** -/
lemma comm_pull_iff {ρ : Cor a E} {σ : Cor a F} {φ : E →ₗ[ℂ] F} :
    Comm (LS.pull f h ρ) (LS.pull f h σ) φ ↔ Comm ρ σ φ :=
  ⟨fun hφ g v => by obtain ⟨g', rfl⟩ := hs g; exact hφ g' v, fun hφ g v => hφ (f g) v⟩

include hs in
lemma irr_pull {ρ : Cor a E} (hρ : Irreducible ρ) : Irreducible (LS.pull f h ρ) :=
  ⟨hρ.1, fun p hp => hρ.2 p fun g v hv => by obtain ⟨g', rfl⟩ := hs g; exact hp g' v hv⟩

include hs in
/-- **The channels stay irreducible and inequivalent.** -/
theorem distinct_pull {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
    {τ : ∀ x, Cor a (X x)} (hτ : Distinct τ) : Distinct (fun x => LS.pull f h (τ x)) :=
  ⟨fun x => irr_pull f h hs (hτ.1 x), fun x y hxy φ hφ => hτ.2 x y hxy φ ((comm_pull_iff f h hs).mp hφ)⟩

end Corep

open Corep

variable {G G' : Type*} [Group G] [Group G'] {a : G → Bool} {a' : G' → Bool} (f : G' →* G)
  (h : ∀ g, a (f g) = a' g) (hs : Function.Surjective f)
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor a (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]

namespace Sys

variable (S : Sys τ L)

/-- **A system of couplings seen through `f`**: the same channels, labels and coupling maps. -/
def pull : Sys (fun x => LS.pull f h (τ x)) L where
  distinct := distinct_pull f h hs S.distinct
  real := fun hf => S.real ((comm_pull_iff f h hs).mp hf)
  coup x y := LS.pullD f h (S.coup x y)
  uniq := S.uniq
  o := S.o
  lab0 := S.lab0
  eq_of_lab := S.eq_of_lab
  fin := S.fin

variable {f h hs}

/-- **The 6-Γ are the same** (`IsRecL`). -/
theorem pull_isRecL {e x y x' z₀ z : C} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ} :
    (S.pull f h hs).IsRecL p₁ q p₀ p κ ↔ S.IsRecL p₁ q p₀ p κ := Iff.rfl

theorem pull_isRecR {e x y y' z₀ z : C} {p₁ : L e y y'} {q : L x y' z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ} :
    (S.pull f h hs).IsRecR p₁ q p₀ p κ ↔ S.IsRecR p₁ q p₀ p κ := Iff.rfl

theorem pull_isRecW {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z}
    {w : ℝ} : (S.pull f h hs).IsRecW l p' p q w ↔ S.IsRecW l p' p q w := Iff.rfl

theorem pull_isSwap {x y z : C} {p : L x y z} {q : L y x z} {s : ℝ} :
    (S.pull f h hs).IsSwap p q s ↔ S.IsSwap p q s := Iff.rfl

/-- **The 9-Γ are the same.** -/
theorem pull_nine (e₁ e₂ e₃ e₄ u : C) (l : Σ x, L e₁ e₃ x × Σ z, L e₂ e₄ z × L x z u)
    (m : Σ x, L e₁ e₂ x × Σ z, L e₃ e₄ z × L x z u) :
    (nine (S.pull f h hs).distinct ((S.pull f h hs).data9 e₁ e₂ e₃ e₄) u l m).1 =
      (nine S.distinct (S.data9 e₁ e₂ e₃ e₄) u l m).1 := rfl

/-- The exchange of three channels is the same. -/
theorem pull_exchange (e₁ e₂ e₃ y : C) (l : Σ x, L e₁ e₃ x × L x e₂ y) (m : Σ x, L e₁ e₂ x × L x e₃ y) :
    ((S.pull f h hs).exchange e₁ e₂ e₃ y l m).1 = (S.exchange e₁ e₂ e₃ y l m).1 := rfl

end Sys

namespace MSys

variable (S : MSys τ L)

/-- **A system with multiplicity seen through `f`.** -/
def pull : MSys (fun x => LS.pull f h (τ x)) L where
  distinct := distinct_pull f h hs S.distinct
  real := fun hf => S.real ((comm_pull_iff f h hs).mp hf)
  coup x y := LS.pullD f h (S.coup x y)

variable {f h hs}

theorem pull_isRecL {e x y x' z₀ z : C} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ} :
    (S.pull f h hs).IsRecL p₁ q p₀ p κ ↔ S.IsRecL p₁ q p₀ p κ := Iff.rfl

theorem pull_isRecW {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z}
    {w : ℝ} : (S.pull f h hs).IsRecW l p' p q w ↔ S.IsRecW l p' p q w := Iff.rfl

theorem pull_isSwap {x y z : C} {p : L x y z} {q : L y x z} {s : ℝ} :
    (S.pull f h hs).IsSwap p q s ↔ S.IsSwap p q s := Iff.rfl

/-- **The 9-Γ with multiplicity are the same.** -/
theorem pull_nine (e₁ e₂ e₃ e₄ u : C) (l : Σ x, L e₁ e₃ x × Σ z, L e₂ e₄ z × L x z u)
    (m : Σ x, L e₁ e₂ x × Σ z, L e₃ e₄ z × L x z u) :
    (nine (S.pull f h hs).distinct ((S.pull f h hs).data9 e₁ e₂ e₃ e₄) u l m).1 =
      (nine S.distinct (S.data9 e₁ e₂ e₃ e₄) u l m).1 := rfl

end MSys

/-- **An isomorphism of groups with time reversal**: `Sys.pull` along it. -/
abbrev Sys.pullIso (S : Sys τ L) (e : G' ≃* G) (h : ∀ g, a (e g) = a' g) :
    Sys (fun x => LS.pull e.toMonoidHom h (τ x)) L :=
  S.pull e.toMonoidHom h e.surjective
