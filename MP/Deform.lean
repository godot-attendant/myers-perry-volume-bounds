module

public import MP.Classification
public import MP.Horizon
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Fixed-mass variations

Write yᵢ = aᵢ / r₊, including its sign. Replace one yᵢ by (1+t)yᵢ and
rescale r₊ to conserve the reduced ADM mass exactly. At fixed mass,
entropy and angular momenta are positive multiples of r₊ and r₊ yᵢ.
-/
@[expose] public section

noncomputable section
namespace MP
open Real Finset Filter Topology

def q (x : ℝ) : ℝ := x / (1+x)
def drift (x t : ℝ) : ℝ := 1 + q x * (2*t+t^2)
def ratio (n : ℕ) (x t : ℝ) : ℝ := root n (drift x t)

lemma drift_eq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    drift x t = (1+x*(1+t)^2)/(1+x) := by
  unfold drift q
  field_simp
  ring

lemma drift_pos {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 < drift x t := by
  rw [drift_eq hx]
  positivity

lemma ratio_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 < ratio n x t :=
  rpow_pos_of_pos (drift_pos hx t) _

@[simp] lemma ratio_zero (n : ℕ) (x : ℝ) : ratio n x 0 = 1 := by
  simp [ratio, root, drift]

lemma ratio_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (ratio n x) (2*q x / n) 0 := by
  have h : HasDerivAt (drift x) (2*q x) 0 := by
    have h0 := hasDerivAt_id' (0:ℝ)
    have he := ((((h0.const_mul 2).add (h0.pow 2)).const_mul (q x)).const_add 1)
    convert he using 1
    · rfl
    norm_num
    ring
  have hd : drift x 0 = 1 := by simp [drift]
  have hr := h.rpow_const (p := (n:ℝ)⁻¹) (Or.inl (by rw [hd]; norm_num))
  rw [hd, one_rpow, mul_one, ← div_eq_mul_inv] at hr
  exact hr

/-- The binomial expansion truncated after its quadratic term. -/
lemma binomial_two (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    1 + (n:ℝ)*z + n*((n:ℝ)-1)/2*z^2 ≤ (1+z)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+z))
    push_cast
    have hc : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos n with he|hp
      · simp [he]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (show (1:ℕ) ≤ n from hp)))
    linarith [mul_nonneg hc (pow_nonneg hz 3)]

/-- A large axis gives a strict, finite inequality, not just a truncated expansion. -/
lemma ratio_lt_tangent {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (hbig : (n:ℝ) < ((n:ℝ)-2)*x) {t : ℝ} (ht : 0 < t) :
    ratio n x t < 1 + 2*q x/n*t := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hxp : 0 < x := hx.lt_of_ne (by intro he; rw [← he] at hbig; linarith)
  have hq : 0 < q x := div_pos hxp (by positivity)
  have hc : q x < (n:ℝ)*((n:ℝ)-1)/2*(2*q x/n)^2 := by
    unfold q
    field_simp
    linarith
  have hz : 0 ≤ 2*q x/n*t := by positivity
  rw [← pow_lt_pow_iff_left₀ (ratio_pos n hx t).le (by positivity) (by omega : n ≠ 0)]
  unfold ratio root
  rw [rpow_inv_natCast_pow (drift_pos hx t).le (by omega : n ≠ 0)]
  apply lt_of_lt_of_le _ (binomial_two n hz)
  have he : (n:ℝ)*(2*q x/n*t) = 2*q x*t := by field_simp
  rw [he, mul_pow (2*q x/n)]
  unfold drift
  linarith [mul_lt_mul_of_pos_right hc (sq_pos_of_pos ht)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def squares (y : ι → ℝ) : ι → ℝ := fun i => (y i)^2
def tilt (y : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j => if j = i then y j * (1+t) else y j

omit [Fintype ι] [DecidableEq ι] in
lemma squares_nonneg (y : ι → ℝ) : ∀ i, 0 ≤ squares y i := fun _ => sq_nonneg _

omit [Fintype ι] in
@[simp] lemma tilt_zero (y : ι → ℝ) (i : ι) : tilt y i 0 = y := by
  funext j
  simp [tilt]

theorem factor_tilt (y : ι → ℝ) (i : ι) (t : ℝ) :
    factor (squares (tilt y i t)) = factor (squares y) * drift (squares y i) t := by
  have he : ∀ j, 1+squares (tilt y i t) j =
      (1+squares y j) * (if j=i then drift (squares y i) t else 1) := by
    intro j
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, drift_eq (squares_nonneg y i), mul_div_cancel₀ _ (by
        have := squares_nonneg y i
        positivity)]
      simp [squares,tilt,mul_pow]
    · simp [squares,tilt,h]
  unfold factor
  simp_rw [he]
  rw [prod_mul_distrib]
  simp

def newRadius (n : ℕ) (r : ℝ) (y : ι → ℝ) (i : ι) (t : ℝ) :=
  r / ratio n (squares y i) t

theorem mass_tilt {n : ℕ} (hn : 0 < n) (r : ℝ) (y : ι → ℝ) (i : ι) (t : ℝ) :
    mass n (newRadius n r y i t) (factor (squares (tilt y i t))) =
      mass n r (factor (squares y)) := by
  unfold mass newRadius ratio root
  rw [factor_tilt, div_pow, rpow_inv_natCast_pow (drift_pos (squares_nonneg y i) t).le hn.ne']
  have hp := drift_pos (squares_nonneg y i) t
  field_simp

theorem heat_tilt_cont (n : ℕ) (y : ι → ℝ) (i : ι) :
    Continuous (fun t => heat n (squares (tilt y i t))) := by
  have he : ∀ j, Continuous (fun t => tilt y i t j) := by
    intro j
    by_cases h : j = i <;> simp [tilt,h] <;> fun_prop
  unfold heat squares
  have h : ∀ j : ι, Continuous (fun t => (tilt y i t j)^2 / (1+(tilt y i t j)^2)) :=
    fun j => ((he j).pow 2).div (continuous_const.add ((he j).pow 2)) (fun _ => by positivity)
  exact continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun j _ => h j))

/-- Fixed-mass scaled entropy plus a linear functional of the angular momenta. -/
def score (p y : ι → ℝ) (r : ℝ) := r + ∑ j, p j * (r*y j)
def intercept (p y : ι → ℝ) := 1 + ∑ j, p j*y j

omit [DecidableEq ι] in
lemma score_eq (p y : ι → ℝ) (r : ℝ) : score p y r = r * intercept p y := by
  unfold score intercept
  rw [mul_add, mul_one, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma intercept_tilt (p y : ι → ℝ) (i : ι) (t : ℝ) :
    intercept p (tilt y i t) = intercept p y + p i * y i * t := by
  have he : ∀ j, p j * tilt y i t j = p j*y j + if j=i then p i*y i*t else 0 := by
    intro j
    by_cases h : j=i <;> simp [tilt,h]
    ring
  unfold intercept
  simp_rw [he, sum_add_distrib]
  simp [add_assoc]

end MP
