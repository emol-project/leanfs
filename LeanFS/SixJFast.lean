import LeanFS.CgRecouple
import LeanFS.RadSum
import LeanFS.TabCertQ

/-!
# The 6j symbol in integers, for the kernel

* `fac` : factorials from a table (`fac_eq`); `bin` : binomial coefficients from them (`bin_eq`).
* `S6` : Racah's sum as an integer, `∑ (-1)^t C(t+1, p₁+1) C(q₁-p₂, t-p₂) C(q₂-p₃, t-p₃) C(q₃-p₄, t-p₄)`, with `p`
  the half sums of the triads and `q` those of the pairs of columns;
  **`racah6_eq`** : `racah6 = (p₁+1)! / ((q₁-p₂)! (q₂-p₃)! (q₃-p₄)!) S6`.
* `sqrtD` : `q √(u / v)` as `(q / v') √(u' v')`, the common factor taken out.
* `cgF`, **`ev_cgF`** : the Clebsch–Gordan coefficient in the same way.
* `U6`, **`ev_U6`** : the recoupling factor `recU` of `cg_recouple`, computed with one division of rationals.
-/

open Finset RacahGeneral
open TabCertQ (allF allF_sound BT)
open RS (force force_eq)

namespace SixJFast

/-- The factorials below 64. -/
def facT : BT ℕ :=
  (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf 1) (BT.lf 263130836933693530167218012160000000)) (BT.nd (BT.lf
  20922789888000) (BT.lf 12413915592536072670862289047373375038521486354677760000000000))) (BT.nd (BT.nd (BT.lf
  40320) (BT.lf 815915283247897734345611269596115894272000000000)) (BT.nd (BT.lf 620448401733239439360000) (BT.lf
  710998587804863451854045647463724949736497978881168458687447040000000000000)))) (BT.nd (BT.nd (BT.nd (BT.lf 24)
  (BT.lf 371993326789901217467999448150835200000000)) (BT.nd (BT.lf 2432902008176640000) (BT.lf
  80658175170943878571660636856403766975289505440883277824000000000000))) (BT.nd (BT.nd (BT.lf 479001600) (BT.lf
  2658271574788448768043625811014615890319638528000000000)) (BT.nd (BT.lf 304888344611713860501504000000) (BT.lf
  8320987112741390144276341183223364380754172606361245952449277696409600000000000000))))) (BT.nd (BT.nd (BT.nd (BT.nd
  (BT.lf 2) (BT.lf 295232799039604140847618609643520000000)) (BT.nd (BT.lf 6402373705728000) (BT.lf
  30414093201713378043612608166064768844377641568960512000000000000))) (BT.nd (BT.nd (BT.lf 3628800) (BT.lf
  1405006117752879898543142606244511569936384000000000)) (BT.nd (BT.lf 403291461126605635584000000) (BT.lf
  2350561331282878571829474910515074683828862318181142924420699914240000000000000)))) (BT.nd (BT.nd (BT.nd (BT.lf
  720) (BT.lf 523022617466601111760007224100074291200000000)) (BT.nd (BT.lf 1124000727777607680000) (BT.lf
  230843697339241380472092742683027581083278564571807941132288000000000000))) (BT.nd (BT.nd (BT.lf 87178291200)
  (BT.lf 5502622159812088949850305428800254892961651752960000000000)) (BT.nd (BT.lf
  265252859812191058636308480000000) (BT.lf
  31469973260387937525653122354950764088012280797258232192163168247821107200000000000000)))))) (BT.nd (BT.nd (BT.nd
  (BT.nd (BT.nd (BT.lf 1) (BT.lf 8683317618811886495518194401280000000)) (BT.nd (BT.lf 355687428096000) (BT.lf
  608281864034267560872252163321295376887552831379210240000000000))) (BT.nd (BT.nd (BT.lf 362880) (BT.lf
  33452526613163807108170062053440751665152000000000)) (BT.nd (BT.lf 15511210043330985984000000) (BT.lf
  40526919504877216755680601905432322134980384796226602145184481280000000000000)))) (BT.nd (BT.nd (BT.nd (BT.lf 120)
  (BT.lf 13763753091226345046315979581580902400000000)) (BT.nd (BT.lf 51090942171709440000) (BT.lf
  4274883284060025564298013753389399649690343788366813724672000000000000))) (BT.nd (BT.nd (BT.lf 6227020800) (BT.lf
  119622220865480194561963161495657715064383733760000000000)) (BT.nd (BT.lf 8841761993739701954543616000000) (BT.lf
  507580213877224798800856812176625227226004528988036003099405939480985600000000000000))))) (BT.nd (BT.nd (BT.nd
  (BT.nd (BT.lf 6) (BT.lf 10333147966386144929666651337523200000000)) (BT.nd (BT.lf 121645100408832000) (BT.lf
  1551118753287382280224243016469303211063259720016986112000000000000))) (BT.nd (BT.nd (BT.lf 39916800) (BT.lf
  60415263063373835637355132068513997507264512000000000)) (BT.nd (BT.lf 10888869450418352160768000000) (BT.lf
  138683118545689835737939019720389406345902876772687432540821294940160000000000000)))) (BT.nd (BT.nd (BT.nd (BT.lf
  5040) (BT.lf 20397882081197443358640281739902897356800000000)) (BT.nd (BT.lf 25852016738884976640000) (BT.lf
  12696403353658275925965100847566516959580321051449436762275840000000000000))) (BT.nd (BT.nd (BT.lf 1307674368000)
  (BT.lf 258623241511168180642964355153611979969197632389120000000000)) (BT.nd (BT.lf
  8222838654177922817725562880000000) (BT.lf
  1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000)))))))

/-- The factorial. -/
def fac (n : ℕ) : ℕ := force n fun n => if Nat.blt n 64 then facT.get n else n.factorial

lemma fac_eq (n : ℕ) : fac n = n.factorial := by
  rw [fac, force_eq]
  split_ifs with h
  · have key : allF 64 (fun n => Nat.beq (facT.get n) (n : ℕ).factorial) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (allF_sound key ⟨n, Nat.blt_eq.mp h⟩)
  · rfl

/-- The binomial coefficient. -/
def bin (n k : ℕ) : ℕ := force n fun n => force k fun k => if Nat.ble k n then fac n / (fac k * fac (n - k)) else 0

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  rw [bin, force_eq, force_eq]
  split_ifs with h
  · rw [fac_eq, fac_eq, fac_eq, Nat.choose_eq_factorial_div_factorial (Nat.ble_eq.mp h)]
  · exact (Nat.choose_eq_zero_of_lt (by rw [Nat.ble_eq] at h; omega)).symm

/-- A term of the sum, without its sign. -/
def trm (p₁ p₂ p₃ p₄ q₁ q₂ q₃ t : ℕ) : ℕ :=
  if Nat.ble p₁ t && Nat.ble p₂ t && Nat.ble p₃ t && Nat.ble p₄ t && Nat.ble t q₁ && Nat.ble t q₂ then
    bin (t + 1) (p₁ + 1) * bin (q₁ - p₂) (t - p₂) * bin (q₂ - p₃) (t - p₃) * bin (q₃ - p₄) (t - p₄) else 0

/-- `∑_{t < n} (-1)^t f t`. -/
def alt (f : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => if Nat.beq (n % 2) 0 then alt f n + (f n : ℤ) else alt f n - (f n : ℤ)

lemma alt_eq (f : ℕ → ℕ) (n : ℕ) : ((alt f n : ℤ) : ℚ) = ∑ t ∈ range n, (-1 : ℚ) ^ t * f t := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, sum_range_succ, ← ih]
    split_ifs with h
    · rw [(Nat.even_iff.2 (Nat.eq_of_beq_eq_true h)).neg_one_pow]; push_cast; ring
    · have : n % 2 = 1 := by rw [Nat.beq_eq] at h; omega
      rw [(Nat.odd_iff.2 this).neg_one_pow]; push_cast; ring

/-- Racah's sum as an integer. -/
def S6 (a b c d e f : ℕ) : ℤ :=
  force ((a + b + c) / 2) fun p₁ => force ((a + e + f) / 2) fun p₂ => force ((d + b + f) / 2) fun p₃ =>
    force ((d + e + c) / 2) fun p₄ => force ((a + b + d + e) / 2) fun q₁ => force ((b + c + e + f) / 2) fun q₂ =>
      force ((c + a + f + d) / 2) fun q₃ => alt (trm p₁ p₂ p₃ p₄ q₁ q₂ q₃) (q₃ + 1)

/-- The denominator of the factor of `S6`. -/
def den6 (a b c d e f : ℕ) : ℕ :=
  fac ((a + b + d + e) / 2 - (a + e + f) / 2) * fac ((b + c + e + f) / 2 - (d + b + f) / 2) *
    fac ((c + a + f + d) / 2 - (d + e + c) / 2)

lemma trm_eq {p₁ p₂ p₃ p₄ q₁ q₂ q₃ t : ℕ} (h : p₁ ≤ t ∧ p₂ ≤ t ∧ p₃ ≤ t ∧ p₄ ≤ t ∧ t ≤ q₁ ∧ t ≤ q₂) (h3 : t ≤ q₃) :
    ((t + 1).factorial : ℚ) / ((t - p₁).factorial * (t - p₂).factorial * (t - p₃).factorial *
      (t - p₄).factorial * (q₁ - t).factorial * (q₂ - t).factorial * (q₃ - t).factorial) =
    (p₁ + 1).factorial / ((q₁ - p₂).factorial * (q₂ - p₃).factorial * (q₃ - p₄).factorial) *
      ((t + 1).choose (p₁ + 1) * (q₁ - p₂).choose (t - p₂) * (q₂ - p₃).choose (t - p₃) *
        (q₃ - p₄).choose (t - p₄)) := by
  obtain ⟨h1, h2, h4, h5, h6, h7⟩ := h
  rw [Nat.cast_choose ℚ (show p₁ + 1 ≤ t + 1 by omega), Nat.cast_choose ℚ (show t - p₂ ≤ q₁ - p₂ by omega),
    Nat.cast_choose ℚ (show t - p₃ ≤ q₂ - p₃ by omega), Nat.cast_choose ℚ (show t - p₄ ≤ q₃ - p₄ by omega),
    show t + 1 - (p₁ + 1) = t - p₁ by omega, show q₁ - p₂ - (t - p₂) = q₁ - t by omega,
    show q₂ - p₃ - (t - p₃) = q₂ - t by omega, show q₃ - p₄ - (t - p₄) = q₃ - t by omega]
  field_simp

/-- **Racah's sum in integers.** -/
theorem racah6_eq (a b c d e f : ℕ) : racah6 a b c d e f =
    (fac ((a + b + c) / 2 + 1) : ℚ) / den6 a b c d e f * S6 a b c d e f := by
  simp only [S6, force_eq]
  rw [racah6, alt_eq, mul_sum, den6]
  refine sum_congr rfl fun t ht => ?_
  have h3 : t ≤ (c + a + f + d) / 2 := Nat.lt_succ_iff.1 (mem_range.1 ht)
  simp only [trm, Bool.and_eq_true, Nat.ble_eq, bin_eq, fac_eq, and_assoc]
  split_ifs with h
  · rw [mul_div_assoc, trm_eq h h3]
    push_cast
    ring
  · simp

/-! ### The recoupling factor -/

/-- `(q / w) √(u / v)`. -/
def sqrtD (q : ℤ) (w u v : ℕ) : RS.T :=
  force u fun u => force v fun v => force (Nat.gcd u v) fun g => force (v / g) fun v' => force (u / g * v') fun r =>
    [((q : ℚ) / ((w * v' : ℕ) : ℚ), r)]

lemma ev_sqrtD (q : ℤ) (w u : ℕ) {v : ℕ} (hv : 0 < v) :
    RS.ev (sqrtD q w u v) = (q : ℝ) / w * √((u : ℝ) / v) := by
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_right u hv
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
  have hv' : 0 < v / Nat.gcd u v := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  simp only [sqrtD, force_eq, RS.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e : (u : ℝ) / v = ((u / Nat.gcd u v : ℕ) : ℝ) / ((v / Nat.gcd u v : ℕ) : ℝ) := by
    have hg' : ((Nat.gcd u v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [← mul_div_mul_right ((u / Nat.gcd u v : ℕ) : ℝ) ((v / Nat.gcd u v : ℕ) : ℝ) hg', ← Nat.cast_mul,
      ← Nat.cast_mul, h1, h2]
  rw [e]
  generalize u / Nat.gcd u v = x
  generalize v / Nat.gcd u v = y at hv'
  have hy : (0 : ℝ) < y := by exact_mod_cast hv'
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg x), Real.sqrt_div (Nat.cast_nonneg x)]
  have hs : √(y : ℝ) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hss := Real.sq_sqrt hy.le
  generalize √(y : ℝ) = s at *
  rw [← hss]
  field_simp

/-- The numerator of `tri`. -/
def triN (a b c : ℕ) : ℕ := fac ((a + b - c) / 2) * fac ((a + c - b) / 2) * fac ((b + c - a) / 2)

/-- The denominator of `tri`. -/
def triD (a b c : ℕ) : ℕ := fac ((a + b + c) / 2 + 1)

lemma tri_eq' (a b c : ℕ) : tri a b c = (triN a b c : ℚ) / triD a b c := by
  simp only [tri, triN, triD, fac_eq]
  push_cast
  rfl

lemma triD_pos (a b c : ℕ) : 0 < triD a b c := by rw [triD, fac_eq]; exact Nat.factorial_pos _

/-- `(-1)^n q`. -/
def sgn (n : ℕ) (q : ℤ) : ℤ := if Nat.beq (n % 2) 0 then q else -q

lemma sgn_eq (n : ℕ) (q : ℤ) : ((sgn n q : ℤ) : ℝ) = (-1) ^ n * q := by
  unfold sgn
  split_ifs with h
  · rw [(Nat.even_iff.2 (Nat.eq_of_beq_eq_true h)).neg_one_pow, one_mul]
  · have : n % 2 = 1 := by rw [Nat.beq_eq] at h; omega
    rw [(Nat.odd_iff.2 this).neg_one_pow]; push_cast; ring

/-- The factor `(-1)^((e₁+e₂+z₀+z)/2) √((π+1)(z₁+1)) {e₁ e₂ π; z₀ z z₁}` as `q √r`. -/
def U6 (e₁ e₂ π z₀ z₁ z : ℕ) : RS.T :=
  force e₁ fun e₁ => force e₂ fun e₂ => force π fun π => force z₀ fun z₀ => force z₁ fun z₁ => force z fun z =>
    sqrtD (sgn ((e₁ + e₂ + z₀ + z) / 2) (fac ((e₁ + e₂ + π) / 2 + 1) * S6 e₁ e₂ π z₀ z z₁)) (den6 e₁ e₂ π z₀ z z₁)
      ((π + 1) * (z₁ + 1) * (triN e₁ e₂ π * triN e₁ z z₁ * triN z₀ e₂ z₁ * triN z₀ z π))
      (triD e₁ e₂ π * triD e₁ z z₁ * triD z₀ e₂ z₁ * triD z₀ z π)

/-- **`U6` is the recoupling factor.** -/
theorem ev_U6 (e₁ e₂ π z₀ z₁ z : ℕ) : RS.ev (U6 e₁ e₂ π z₀ z₁ z) = recU e₁ e₂ π z₀ z₁ z := by
  have h1 := triD_pos e₁ e₂ π
  have h2 := triD_pos e₁ z z₁
  have h3 := triD_pos z₀ e₂ z₁
  have h4 := triD_pos z₀ z π
  simp only [U6, force_eq]
  rw [ev_sqrtD _ _ _ (by positivity), sgn_eq, recU, sixj, racah6_eq]
  simp only [tri_eq']
  have e : (((π + 1) * (z₁ + 1) * (triN e₁ e₂ π * triN e₁ z z₁ * triN z₀ e₂ z₁ * triN z₀ z π) : ℕ) : ℝ) /
      ((triD e₁ e₂ π * triD e₁ z z₁ * triD z₀ e₂ z₁ * triD z₀ z π : ℕ) : ℝ) = (((π + 1) * (z₁ + 1) : ℕ) : ℝ) *
      (((triN e₁ e₂ π : ℚ) / triD e₁ e₂ π * ((triN e₁ z z₁ : ℚ) / triD e₁ z z₁) *
        ((triN z₀ e₂ z₁ : ℚ) / triD z₀ e₂ z₁) * ((triN z₀ z π : ℚ) / triD z₀ z π) : ℚ) : ℝ) := by
    push_cast
    field_simp
  rw [e, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

/-! ### Clebsch–Gordan coefficients -/

/-- A term of Racah's sum for `cg`, without its sign. -/
def trmC (n₁ n₂ p a b z : ℕ) : ℕ :=
  if Nat.ble z a && Nat.ble p (b + z) then bin p z * bin (n₁ - p) (a - z) * bin (n₂ - p) (b + z - p) else 0

lemma Z_alt (n₁ n₂ p a b : ℕ) : ((Su2Corep.Z n₁ n₂ p a b : ℤ) : ℚ) = ((alt (trmC n₁ n₂ p a b) (p + 1) : ℤ) : ℚ) := by
  rw [alt_eq, Su2Corep.Z, Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [trmC, Bool.and_eq_true, Nat.ble_eq, bin_eq]
  split_ifs <;> push_cast <;> ring

/-- `⟨j₁ m₁ j₂ m₂|J M⟩` as `q √r` (labels as in `RacahGeneral.cg`). -/
def cgF (n₁ n₂ p a b q : ℕ) : RS.T :=
  force n₁ fun n₁ => force n₂ fun n₂ => force p fun p => force a fun a => force b fun b => force q fun q =>
    if Nat.beq (a + b) (p + q) then
      if Nat.ble p n₁ && Nat.ble p n₂ then
        sqrtD (alt (trmC n₁ n₂ p a b) (p + 1)) (fac p * fac (n₁ - p) * fac (n₂ - p))
          ((n₁ + n₂ - 2 * p + 1) * fac (n₁ - p) * fac (n₂ - p) * fac p * fac (n₁ + n₂ - 2 * p - q) * fac q * fac a *
            fac (n₁ - a) * fac b * fac (n₂ - b)) (fac (n₁ + n₂ - p + 1))
      else RS.sqrtQ (Su2Coupling.racahSum n₁ n₂ p a b) (Su2Coupling.racahRad n₁ n₂ p a b q)
    else []

/-- **`cgF` is the Clebsch–Gordan coefficient.** -/
theorem ev_cgF (n₁ n₂ p a b q : ℕ) : RS.ev (cgF n₁ n₂ p a b q) = cg n₁ n₂ p a b q := by
  simp only [cgF, force_eq, cg, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq]
  split_ifs with h h'
  · rw [ev_sqrtD _ _ _ (by rw [fac_eq]; exact Nat.factorial_pos _), Su2Corep.racahSum_eq h'.1 h'.2, Z_alt,
      Su2Coupling.racahRad]
    simp only [fac_eq]
    push_cast
    rfl
  · rw [RS.ev_sqrtQ _ (by unfold Su2Coupling.racahRad; positivity)]
  · rfl

end SixJFast
