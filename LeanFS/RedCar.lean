import LeanFS.CgOrth
import LeanFS.CfpCar

/-!
# Creation operators from reduced elements: no state is needed (relativistic stage, step 4c)

A shell of spin `e/2` (orbitals `|j m⟩`, `t = j - m`), terms with doubled angular momenta `J`, and reduced elements
`R c p` of `a⁺` : `⟨c M|a⁺_t|p M'⟩ = ⟨e t, J_p M'|J_c M⟩ R c p`.

* **`red_prod`** : the coupled product of two operators given by reduced elements is given by reduced elements, the
  sum over the intermediate terms with the recoupling factor `recU` (a 6j symbol).
* `Acts`, **`Acts.comp`** : the same for operators on any space that act on families of vectors.
* `cg_inv` : a matrix indexed by two projections vanishes when all its coupled components do.
* `RedTab` : terms and reduced elements for every number of electrons; `RedTab.A` : the matrices of creation.
* `RedTab.Red` : **the anticommutation relations in reduced form**: finite sums over terms, no projection in them.
* **`RedTab.cfp`** : they imply `CfpCar.Cfp`. So the states exist in every Fock space (`CfpCar.create`, `orthonormal`),
  and the numbers `R` are their reduced elements.
-/

open Matrix
open scoped ComplexConjugate

namespace RacahGeneral

/-! ### Products -/

/-- The entry of an operator of rank `k` with the reduced element `r`. -/
noncomputable def we (k Jp Jc t mp mc : ℕ) (r : ℝ) : ℝ := cg k Jp ((k + Jp - Jc) / 2) t mp mc * r

/-- The reduced element of a coupled product. -/
noncomputable def redMul {Q : Type*} [Fintype Q] (kx ky π Jp Jc : ℕ) (Jq : Q → ℕ) (x y : Q → ℝ) : ℝ :=
  if Tri π Jp Jc = true then ∑ q, x q * y q * recU kx ky π Jp (Jq q) Jc else 0

/-- **The product formula.** -/
theorem red_prod {Q : Type*} [Fintype Q] {kx ky π Jp Jc : ℕ} {Jq : Q → ℕ} {x y : Q → ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri kx (Jq q) Jc = true) (hy : ∀ q, y q ≠ 0 → Tri ky Jp (Jq q) = true)
    (hπ : Tri kx ky π = true) {t mp mc : ℕ} (ht : t ≤ π) (hp : mp ≤ Jp) (hc : mc ≤ Jc) :
    ∑ a : Fin (kx + 1), ∑ b : Fin (ky + 1), cg kx ky ((kx + ky - π) / 2) a b t *
      ∑ q, ∑ m : Fin (Jq q + 1), we kx (Jq q) Jc a m mc (x q) * we ky Jp (Jq q) b mp m (y q) =
    we π Jp Jc t mp mc (redMul kx ky π Jp Jc Jq x y) := by
  have e : ∀ q, x q * y q * ∑ a : Fin (kx + 1), ∑ b : Fin (ky + 1), cg kx ky ((kx + ky - π) / 2) a b t *
      ∑ m : Fin (Jq q + 1), cg kx (Jq q) ((kx + Jq q - Jc) / 2) a m mc * cg ky Jp ((ky + Jp - Jq q) / 2) b mp m =
      x q * y q * if Tri π Jp Jc = true then recU kx ky π Jp (Jq q) Jc * cg π Jp ((π + Jp - Jc) / 2) t mp mc else 0 := by
    intro q
    by_cases h1 : x q = 0
    · simp [h1]
    by_cases h2 : y q = 0
    · simp [h2]
    rw [cg_recouple hπ (hy q h2) (hx q h1) ht hp hc]
  trans ∑ q, x q * y q * ∑ a : Fin (kx + 1), ∑ b : Fin (ky + 1), cg kx ky ((kx + ky - π) / 2) a b t *
      ∑ m : Fin (Jq q + 1), cg kx (Jq q) ((kx + Jq q - Jc) / 2) a m mc * cg ky Jp ((ky + Jp - Jq q) / 2) b mp m
  · simp only [Finset.mul_sum, we]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  · rw [Finset.sum_congr rfl fun q _ => e q, we, redMul]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    · simp

/-! ### Operators that act on families of vectors -/

section Acts

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The operator `X` of rank `k` takes the family `P` of multiplets into the family `Q`, with the reduced elements `R`. -/
def Acts {P Q : Type*} [Fintype Q] (k : ℕ) (X : ℕ → F →ₗ[ℂ] F) (Jp : P → ℕ) (p : P → ℕ → F) (Jq : Q → ℕ)
    (q : Q → ℕ → F) (R : Q → P → ℝ) : Prop :=
  (∀ c i, R c i ≠ 0 → Tri k (Jp i) (Jq c) = true) ∧ ∀ t ≤ k, ∀ i, ∀ m ≤ Jp i,
    X t (p i m) = ∑ c, ∑ m' : Fin (Jq c + 1), (we k (Jp i) (Jq c) t m m' (R c i) : ℂ) • q c m'

/-- The coupled product `(X Y)^π`, `X` on the left. -/
noncomputable def cpl (kx ky π : ℕ) (X Y : ℕ → F →ₗ[ℂ] F) (t : ℕ) : F →ₗ[ℂ] F :=
  ∑ a : Fin (kx + 1), ∑ b : Fin (ky + 1), (cg kx ky ((kx + ky - π) / 2) a b t : ℂ) • (X a ∘ₗ Y b)

/-- **The product formula for operators.** -/
theorem Acts.comp {P Q S : Type*} [Fintype Q] [Fintype S] {kx ky π : ℕ} {X Y : ℕ → F →ₗ[ℂ] F}
    {Jp : P → ℕ} {p : P → ℕ → F} {Jq : Q → ℕ} {q : Q → ℕ → F} {Js : S → ℕ} {s : S → ℕ → F} {Rx : S → Q → ℝ} {Ry : Q → P → ℝ}
    (hx : Acts kx X Jq q Js s Rx) (hy : Acts ky Y Jp p Jq q Ry) (hπ : Tri kx ky π = true) :
    Acts π (cpl kx ky π X Y) Jp p Js s fun c i => redMul kx ky π (Jp i) (Js c) Jq (Rx c) (fun r => Ry r i) := by
  refine ⟨fun c i h => by by_contra h'; exact h (ite_eq_right h'), fun t ht i m hm => ?_⟩
  have e : ∀ (c : S) (m' : Fin (Js c + 1)), _ := fun c m' =>
    red_prod (x := Rx c) (y := fun r => Ry r i) (Jq := Jq) (fun r => hx.1 c r) (fun r => hy.1 r i) hπ ht hm
      (Nat.lt_succ_iff.1 m'.2)
  simp only [← e, cpl, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have e1 : ∀ (a : Fin (kx + 1)) (b : Fin (ky + 1)), X a (Y b (p i m)) = ∑ c, ∑ m' : Fin (Js c + 1),
      ((∑ r, ∑ n : Fin (Jq r + 1), we kx (Jq r) (Js c) a n m' (Rx c r) * we ky (Jp i) (Jq r) b m n (Ry r i) : ℝ) : ℂ) •
        s c m' := by
    intro a b
    rw [hy.2 b (Nat.lt_succ_iff.1 b.2) i m hm]
    simp only [map_sum, map_smul]
    have e2 : ∀ (r : Q) (n : Fin (Jq r + 1)), X a (q r n) = _ := fun r n =>
      hx.2 a (Nat.lt_succ_iff.1 a.2) r n (Nat.lt_succ_iff.1 n.2)
    simp only [e2, Finset.smul_sum, smul_smul, Complex.ofReal_sum, Finset.sum_smul]
    -- r, n, c, m'  ->  c, m', r, n
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_mul, mul_comm]
  simp only [e1, Finset.smul_sum, smul_smul]
  -- a, b, c, m'  ->  c, m', a, b
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]

end Acts

/-! ### From the coupled components back to the projections -/

/-- A matrix in two projections vanishes when its coupled components do. -/
theorem cg_inv {k l : ℕ} {M : Fin (k + 1) → Fin (l + 1) → ℝ}
    (h : ∀ π, Tri k l π = true → ∀ t ≤ π, ∑ a : Fin (k + 1), ∑ b : Fin (l + 1), cg k l ((k + l - π) / 2) a b t * M a b = 0) : M = 0 := by
  funext a b
  have e : M a b = ∑ a', ∑ b', (if a' = a ∧ b' = b then (1 : ℝ) else 0) * M a' b' := by
    rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp),
      Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  rw [e]
  simp only [← cg_complete a _ b _, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases hπ : Tri k l π = true
  · simp only [ite_eq_left hπ, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have := h π hπ t (Nat.lt_succ_iff.1 t.2)
    calc _ = cg k l ((k + l - π) / 2) a b t * ∑ a' : Fin (k + 1), ∑ b' : Fin (l + 1),
          cg k l ((k + l - π) / 2) a' b' t * M a' b' := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [this, mul_zero]
  · simp [hπ]

/-! ### The adjoint -/

/-- The reduced element of `ã` (from the term `p` to the term `q`) from the one of `a⁺` (from `q` to `p`). -/
noncomputable def tld (e Jq Jp : ℕ) (r : ℝ) : ℝ :=
  (-1) ^ e * (-1) ^ ((e + Jp - Jq) / 2) * (√((Jp : ℝ) + 1) / √((Jq : ℝ) + 1)) * r

/-- **`ã_t = (-1)^t a_(e-t)` is a tensor**: its entries. -/
theorem we_tld {e Jq Jp t mq mp : ℕ} {r : ℝ} (h : r ≠ 0 → Tri e Jq Jp = true) (ht : t ≤ e) (hq : mq ≤ Jq) (hp : mp ≤ Jp) :
    (-1) ^ t * we e Jq Jp (e - t) mq mp r = we e Jp Jq t mp mq (tld e Jq Jp r) := by
  by_cases hr : r = 0
  · simp [hr, we, tld]
  have f := cg_flip (h hr) (Nat.sub_le e t) hq hp
  rw [Nat.sub_sub_self ht] at f
  have h0 : √((Jq : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs : (-1 : ℝ) ^ t * (-1) ^ (e - t) = (-1) ^ e := by rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [we, we, tld, ← hs]
  have f' := eq_div_of_mul_eq h0 f
  rw [f']
  field_simp

lemma tld_ne {e Jq Jp : ℕ} {r : ℝ} (h : tld e Jq Jp r ≠ 0) : r ≠ 0 := fun h' => h (by simp [tld, h'])

lemma tri_rot {a b c : ℕ} (h : Tri a b c = true) : Tri a c b = true := by
  rw [tri_iff] at h ⊢; omega

/-- The scalar operator: `⟨0 0, J m|J m'⟩ = δ`. -/
lemma cg_scalar_left {n b q : ℕ} (hb : b ≤ n) (hq : q ≤ n) : cg 0 n 0 0 b q = if b = q then 1 else 0 := by
  rw [cg_swap n 0 0 b 0 q, pow_zero, one_mul, cg_scalar_right hb hq]

/-! ### The relations, between fixed terms -/

section Rel

variable {e : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]

/-- **`{a⁺, a⁺} = 0`** from its reduced form. -/
theorem anti_red {Jp Jc : ℕ} {Jq : Q → ℕ} {x y : Q → ℝ} (hx : ∀ q, x q ≠ 0 → Tri e (Jq q) Jc = true)
    (hy : ∀ q, y q ≠ 0 → Tri e Jp (Jq q) = true)
    (h : ∀ π, Tri e e π = true → ((e + e - π) / 2) % 2 = 0 → redMul e e π Jp Jc Jq x y = 0)
    {mp mc : ℕ} (hp : mp ≤ Jp) (hc : mc ≤ Jc) (u v : Fin (e + 1)) :
    (∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc u m mc (x q) * we e Jp (Jq q) v mp m (y q)) +
      ∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc v m mc (x q) * we e Jp (Jq q) u mp m (y q) = 0 := by
  let M : Fin (e + 1) → Fin (e + 1) → ℝ := fun a b =>
    ∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc a m mc (x q) * we e Jp (Jq q) b mp m (y q)
  have key : (fun a b => M a b + M b a) = 0 := by
    refine cg_inv fun π hπ t ht => ?_
    have e1 := red_prod (x := x) (y := y) (Jq := Jq) hx hy hπ ht hp hc
    have e2 : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1), cg e e ((e + e - π) / 2) a b t * M b a =
        (-1) ^ ((e + e - π) / 2) * we π Jp Jc t mp mc (redMul e e π Jp Jc Jq x y) := by
      rw [← e1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cg_swap e e _ b a t, mul_assoc]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [e2]
    change (∑ a : Fin (e + 1), ∑ b : Fin (e + 1), _) + _ = _
    rw [e1]
    by_cases hev : ((e + e - π) / 2) % 2 = 0
    · rw [h π hπ hev]; simp [we]
    · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
  exact congrFun (congrFun key u) v

/-- **`a⁺_u a_v + a_v a⁺_u = δ_uv`** from its reduced form. `Q` : the terms below, `S` : the terms above; `x q`, `x' q`
the elements from `q` to the two terms `c`, `p`; `y s`, `y' s` those from `c`, `p` to `s`. -/
theorem car_red {Jp Jc : ℕ} {Jq : Q → ℕ} {Js : S → ℕ} {x x' : Q → ℝ} {y y' : S → ℝ} {same : Prop} [Decidable same]
    (hsame : same → Jp = Jc) (hx : ∀ q, x q ≠ 0 → Tri e (Jq q) Jc = true) (hx' : ∀ q, x' q ≠ 0 → Tri e (Jq q) Jp = true)
    (hy : ∀ s, y s ≠ 0 → Tri e Jc (Js s) = true) (hy' : ∀ s, y' s ≠ 0 → Tri e Jp (Js s) = true)
    (h : ∀ π, Tri e e π = true → redMul e e π Jp Jc Jq x (fun q => tld e (Jq q) Jp (x' q)) +
      (-1) ^ ((e + e - π) / 2) * redMul e e π Jp Jc Js (fun s => tld e Jc (Js s) (y s)) y' =
        if π = 0 ∧ same then (-1) ^ e * √((e : ℝ) + 1) else 0)
    {mp mc : ℕ} (hp : mp ≤ Jp) (hc : mc ≤ Jc) (u v : Fin (e + 1)) :
    (∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc u m mc (x q) * we e (Jq q) Jp v m mp (x' q)) +
      ∑ s, ∑ m : Fin (Js s + 1), we e Jc (Js s) v mc m (y s) * we e Jp (Js s) u mp m (y' s) =
    if u = v ∧ same ∧ mp = mc then 1 else 0 := by
  let rv : Fin (e + 1) → Fin (e + 1) := fun b => ⟨e - b, by omega⟩
  let M : Fin (e + 1) → Fin (e + 1) → ℝ := fun a b =>
    ∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc a m mc (x q) * we e Jp (Jq q) b mp m (tld e (Jq q) Jp (x' q))
  let N : Fin (e + 1) → Fin (e + 1) → ℝ := fun a b =>
    ∑ s, ∑ m : Fin (Js s + 1), we e (Js s) Jc b m mc (tld e Jc (Js s) (y s)) * we e Jp (Js s) a mp m (y' s)
  let D : ℝ := if same ∧ mp = mc then 1 else 0
  have hu : ∀ a b : Fin (e + 1), cg e e e a b 0 * √((e : ℝ) + 1) = if (a : ℕ) + b = e then (-1) ^ (a : ℕ) else 0 :=
    fun a b => cg_zero (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 b.2)
  have key : (fun a b => M a b + N a b - (-1) ^ e * √((e : ℝ) + 1) * D * cg e e e a b 0) = 0 := by
    refine cg_inv fun π hπ t ht => ?_
    have e1 := red_prod (x := x) (y := fun q => tld e (Jq q) Jp (x' q)) (Jq := Jq) hx
      (fun q hq => tri_rot (hx' q (tld_ne hq))) hπ ht hp hc
    have e2 := red_prod (x := fun s => tld e Jc (Js s) (y s)) (y := y') (Jq := Js)
      (fun s hs => tri_rot (hy s (tld_ne hs))) hy' hπ ht hp hc
    have e3 : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1), cg e e ((e + e - π) / 2) a b t * N a b = (-1) ^ ((e + e - π) / 2) *
        we π Jp Jc t mp mc (redMul e e π Jp Jc Js (fun s => tld e Jc (Js s) (y s)) y') := by
      rw [← e2, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cg_swap e e _ b a t, mul_assoc]
    have h0 : Tri e e 0 = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
    have e4 : ∑ a : Fin (e + 1), ∑ b : Fin (e + 1), cg e e ((e + e - π) / 2) a b t * ((-1) ^ e * √((e : ℝ) + 1) * D *
        cg e e e a b 0) = (-1) ^ e * √((e : ℝ) + 1) * D * if π = 0 ∧ t = 0 then 1 else 0 := by
      have o := cg_orth hπ h0 ht (le_refl 0)
      rw [show (e + e - 0) / 2 = e by omega] at o
      rw [← o, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [e3, e4]
    change (∑ a : Fin (e + 1), ∑ b : Fin (e + 1), _) + _ - _ = _
    rw [e1]
    have hh := h π hπ
    have e5 : we π Jp Jc t mp mc (redMul e e π Jp Jc Jq x fun q => tld e (Jq q) Jp (x' q)) + (-1) ^ ((e + e - π) / 2) *
        we π Jp Jc t mp mc (redMul e e π Jp Jc Js (fun s => tld e Jc (Js s) (y s)) y') =
        cg π Jp ((π + Jp - Jc) / 2) t mp mc * if π = 0 ∧ same then (-1) ^ e * √((e : ℝ) + 1) else 0 := by
      rw [← hh, we, we]; ring
    rw [e5]
    by_cases hz : π = 0
    · subst hz
      have ht0 : t = 0 := by omega
      subst ht0
      by_cases hs : same
      · have hJ := hsame hs
        subst hJ
        rw [show (0 + Jp - Jp) / 2 = 0 by omega, cg_scalar_left hp hc]
        simp only [D, hs, true_and, and_self, ite_true]
        ring
      · simp [D, hs]
    · simp [hz]
  have k2 := congrFun (congrFun key u) (rv v)
  simp only [Pi.zero_apply] at k2
  have hv : (v : ℕ) ≤ e := Nat.lt_succ_iff.1 v.2
  have hsq : ((-1 : ℝ) ^ (e - (v : ℕ))) * (-1) ^ (e - (v : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- the entries of `ã`
  have m1 : M u (rv v) = (-1) ^ (e - (v : ℕ)) *
      ∑ q, ∑ m : Fin (Jq q + 1), we e (Jq q) Jc u m mc (x q) * we e (Jq q) Jp v m mp (x' q) := by
    simp only [M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => ?_
    change _ * we e Jp (Jq q) (e - v) mp m _ = _
    rw [← we_tld (hx' q) (Nat.sub_le e v) (Nat.lt_succ_iff.1 m.2) hp, Nat.sub_sub_self hv]
    ring
  have m2 : N u (rv v) = (-1) ^ (e - (v : ℕ)) *
      ∑ s, ∑ m : Fin (Js s + 1), we e Jc (Js s) v mc m (y s) * we e Jp (Js s) u mp m (y' s) := by
    simp only [N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => ?_
    change we e (Js s) Jc (e - v) m mc _ * _ = _
    rw [← we_tld (hy s) (Nat.sub_le e v) hc (Nat.lt_succ_iff.1 m.2), Nat.sub_sub_self hv]
    ring
  have hcg := hu u (rv v)
  change cg e e e u (e - v : ℕ) 0 * _ = if (u : ℕ) + (e - v : ℕ) = e then _ else 0 at hcg
  have m3 : (-1) ^ e * √((e : ℝ) + 1) * D * cg e e e u (rv v) 0 = (-1) ^ (e - (v : ℕ)) * if u = v then D else 0 := by
    change (-1) ^ e * √((e : ℝ) + 1) * D * cg e e e u (e - v : ℕ) 0 = _
    trans (-1) ^ e * D * (cg e e e u (e - v : ℕ) 0 * √((e : ℝ) + 1))
    · ring
    rw [hcg]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      have : (-1 : ℝ) ^ e * (-1) ^ (u : ℕ) = (-1) ^ (e - (u : ℕ)) := by
        rw [← pow_add]; exact neg_one_pow_congr (by omega)
      rw [← this]; ring
    · rw [ite_eq_right (fun h => huv (Fin.ext (by omega))), ite_eq_right huv]; ring
  rw [m1, m2, m3, ← mul_add, ← mul_sub] at k2
  have k3 := (mul_eq_zero.1 k2).resolve_left (by positivity)
  rw [sub_eq_zero] at k3
  rw [k3]
  simp only [D]
  split_ifs <;> simp_all

/-- `∑ a⁺_u a_u` from its reduced form. -/
theorem num_red {Jc Jc' : ℕ} {Jq : Q → ℕ} {x x' : Q → ℝ} {same : Prop} [Decidable same] (hsame : same → Jc = Jc') {n : ℝ}
    (hx : ∀ q, x q ≠ 0 → Tri e (Jq q) Jc = true) (hx' : ∀ q, x' q ≠ 0 → Tri e (Jq q) Jc' = true)
    (h : Jc = Jc' → ∑ q, x q * x' q = if same then n else 0) {m m' : ℕ} (hm : m ≤ Jc) (hm' : m' ≤ Jc') :
    ∑ u : Fin (e + 1), ∑ q, ∑ k : Fin (Jq q + 1), we e (Jq q) Jc u k m (x q) * we e (Jq q) Jc' u k m' (x' q) =
      if same ∧ m = m' then n else 0 := by
  rw [Finset.sum_comm]
  have e1 : ∀ q, ∑ u : Fin (e + 1), ∑ k : Fin (Jq q + 1), we e (Jq q) Jc u k m (x q) * we e (Jq q) Jc' u k m' (x' q) =
      x q * x' q * if Jc = Jc' ∧ m = m' then 1 else 0 := by
    intro q
    by_cases h1 : x q = 0
    · simp [h1, we]
    by_cases h2 : x' q = 0
    · simp [h2, we]
    rw [← cg_orth (hx q h1) (hx' q h2) hm hm', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [we, we]; ring
  rw [Finset.sum_congr rfl fun q _ => e1 q, ← Finset.sum_mul]
  by_cases hJ : Jc = Jc'
  · rw [h hJ]
    by_cases hs : same <;> by_cases hmm : m = m' <;> simp [hs, hJ, hmm]
  · rw [ite_eq_right fun h => hJ h.1, ite_eq_right fun h => hJ (hsame h.1), mul_zero]

end Rel

/-! ### The table -/

/-- Terms and reduced elements of `a⁺` for every number of electrons. -/
structure RedTab where
  /-- twice the spin of the shell -/
  e : ℕ
  /-- the terms -/
  ι : ℕ → Type
  [fin : ∀ n, Fintype (ι n)]
  [dec : ∀ n, DecidableEq (ι n)]
  /-- twice the angular momentum of a term -/
  J : ∀ n, ι n → ℕ
  /-- the reduced elements -/
  R : ∀ n, ι (n + 1) → ι n → ℝ

namespace RedTab

attribute [instance] RedTab.fin RedTab.dec

variable (T : RedTab)

/-- The states: a term and `J - M`. -/
abbrev κ (n : ℕ) := Σ j : T.ι n, Fin (T.J n j + 1)

/-- **The matrices of creation**, by the Wigner–Eckart theorem. -/
noncomputable def A (n : ℕ) (u : Fin (T.e + 1)) : Matrix (T.κ (n + 1)) (T.κ n) ℂ := fun c p =>
  (we T.e (T.J n p.1) (T.J (n + 1) c.1) u p.2 c.2 (T.R n c.1 p.1) : ℂ)

/-- **The relations of `a⁺`, `a` in reduced form**: sums over terms. -/
structure Red : Prop where
  tri : ∀ n c p, T.R n c p ≠ 0 → Tri T.e (T.J n p) (T.J (n + 1) c) = true
  anti : ∀ n c p π, Tri T.e T.e π = true → ((T.e + T.e - π) / 2) % 2 = 0 →
    redMul T.e T.e π (T.J n p) (T.J (n + 2) c) (T.J (n + 1)) (T.R (n + 1) c) (fun q => T.R n q p) = 0
  zero : ∀ c p π, Tri T.e T.e π = true →
    (-1) ^ ((T.e + T.e - π) / 2) * redMul T.e T.e π (T.J 0 p) (T.J 0 c) (T.J 1)
      (fun s => tld T.e (T.J 0 c) (T.J 1 s) (T.R 0 s c)) (fun s => T.R 0 s p) =
        if π = 0 ∧ p = c then (-1) ^ T.e * √((T.e : ℝ) + 1) else 0
  car : ∀ n c p π, Tri T.e T.e π = true →
    redMul T.e T.e π (T.J (n + 1) p) (T.J (n + 1) c) (T.J n) (T.R n c)
      (fun q => tld T.e (T.J n q) (T.J (n + 1) p) (T.R n p q)) +
    (-1) ^ ((T.e + T.e - π) / 2) * redMul T.e T.e π (T.J (n + 1) p) (T.J (n + 1) c) (T.J (n + 2))
      (fun s => tld T.e (T.J (n + 1) c) (T.J (n + 2) s) (T.R (n + 1) s c)) (fun s => T.R (n + 1) s p) =
        if π = 0 ∧ p = c then (-1) ^ T.e * √((T.e : ℝ) + 1) else 0
  num : ∀ n c c', T.J (n + 1) c = T.J (n + 1) c' → ∑ q, T.R n c q * T.R n c' q = if c = c' then (n + 1 : ℝ) else 0

variable {T}

lemma ite_sigma {n : ℕ} (c p : T.κ n) (u v : Fin (T.e + 1)) :
    ((if u = v ∧ p.1 = c.1 ∧ (p.2 : ℕ) = c.2 then 1 else 0 : ℝ) : ℂ) =
      (if u = v then (1 : Matrix (T.κ n) (T.κ n) ℂ) else 0) c p := by
  obtain ⟨c, m⟩ := c
  obtain ⟨p, m'⟩ := p
  by_cases huv : u = v
  · simp only [huv, true_and, ite_true, Matrix.one_apply]
    by_cases h : p = c
    · subst h
      by_cases h' : m' = m
      · subst h'; simp
      · rw [ite_eq_right (fun h => h' (Fin.ext h.2)), ite_eq_right (fun h => h' (by simpa using h.symm))]
        simp
    · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right (fun h' => h (congrArg Sigma.fst h').symm)]
      simp
  · simp [huv]

/-- **The reduced relations are enough**: the matrices satisfy the anticommutation relations of creation operators. -/
theorem cfp (h : T.Red) : CfpCar.Cfp (κ := T.κ) T.A where
  anti n u v := by
    ext c p
    have e1 := anti_red (Jq := T.J (n + 1)) (x := T.R (n + 1) c.1) (y := fun q => T.R n q p.1) (fun q => h.tri _ _ _)
      (fun q => h.tri _ _ _) (h.anti n c.1 p.1) (Nat.lt_succ_iff.1 p.2.2) (Nat.lt_succ_iff.1 c.2.2) u v
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_sigma, A]
    exact_mod_cast e1
  zero u v := by
    ext c p
    have e1 := car_red (Q := Empty) (S := T.ι 1) (Jq := fun _ => 0) (Js := T.J 1) (x := fun _ => 0) (x' := fun _ => 0)
      (y := fun s => T.R 0 s c.1) (y' := fun s => T.R 0 s p.1) (same := p.1 = c.1) (fun h => by rw [h])
      (fun q => q.elim) (fun q => q.elim) (fun s => h.tri _ _ _) (fun s => h.tri _ _ _)
      (fun π hπ => by
        have z := h.zero c.1 p.1 π hπ
        rw [← z, show redMul T.e T.e π (T.J 0 p.1) (T.J 0 c.1) (fun _ : Empty => 0) (fun _ => 0)
          (fun q => tld T.e 0 (T.J 0 p.1) 0) = 0 by simp [redMul], zero_add])
      (Nat.lt_succ_iff.1 p.2.2) (Nat.lt_succ_iff.1 c.2.2) u v
    rw [← ite_sigma c p u v, ← e1]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, A, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  car n u v := by
    ext c p
    have e1 := car_red (Jq := T.J n) (Js := T.J (n + 2)) (x := T.R n c.1) (x' := T.R n p.1)
      (y := fun s => T.R (n + 1) s c.1) (y' := fun s => T.R (n + 1) s p.1) (same := p.1 = c.1) (fun h => by rw [h])
      (fun q => h.tri _ _ _) (fun q => h.tri _ _ _) (fun s => h.tri _ _ _) (fun s => h.tri _ _ _)
      (h.car n c.1 p.1) (Nat.lt_succ_iff.1 p.2.2) (Nat.lt_succ_iff.1 c.2.2) u v
    rw [← ite_sigma c p u v, ← e1]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, A,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  num n := by
    ext c c'
    have e1 := num_red (e := T.e) (Jq := T.J n) (x := T.R n c.1) (x' := T.R n c'.1) (same := c'.1 = c.1) (n := (n + 1 : ℝ))
      (fun h => by rw [h]) (fun q => h.tri _ _ _) (fun q => h.tri _ _ _)
      (fun hJ => by rw [h.num n c.1 c'.1 hJ]; simp only [eq_comm])
      (Nat.lt_succ_iff.1 c.2.2) (Nat.lt_succ_iff.1 c'.2.2)
    have e2 := ite_sigma c c' (0 : Fin (T.e + 1)) 0
    simp only [true_and, ite_true] at e2
    rw [Matrix.smul_apply, ← e2, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, A, Complex.star_def, Complex.conj_ofReal]
    have e3 := congrArg (fun x : ℝ => (x : ℂ)) e1
    push_cast at e3
    rw [e3]
    by_cases hs : c'.1 = c.1 <;> by_cases hm : (c.2 : ℕ) = c'.2
    · simp [hs, hm]
    · simp [hs, hm, Ne.symm hm]
    · simp [hs]
    · simp [hs]

end RedTab

end RacahGeneral
