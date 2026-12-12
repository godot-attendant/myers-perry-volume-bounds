module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-!
# Normalized length scales in the flat Myers–Perry family

We use D = n + 3, r = r₊, and xᵢ = (aᵢ / r)².
The geometric input is the flat-space equation of state, not Einstein's equations.
For ω the area of a unit (D−2)-sphere, the three reduced quantities are
16πM/((D−2)ω), (D−1)V/ω and A/ω.  Their roots are the three sides
of (48) in Mann, Pourhassan and Dehghani, arXiv:2609.14108v1.
-/
@[expose] public section

noncomputable section
namespace MP
open Finset Real

variable {ι : Type*} [Fintype ι]

def total (x : ι → ℝ) : ℝ := ∑ i, x i
def factor (x : ι → ℝ) : ℝ := ∏ i, (1 + x i)
def boost (n : ℕ) (s : ℝ) : ℝ := 1 + s / (n + 1 : ℝ)
def mass (n : ℕ) (r p : ℝ) : ℝ := r ^ n * p
def volume (n : ℕ) (r p s : ℝ) : ℝ := r ^ (n+2) * p * boost n s
def area (n : ℕ) (r p : ℝ) : ℝ := r ^ (n+1) * p

def root (d : ℕ) (x : ℝ) : ℝ := x ^ (d : ℝ)⁻¹
def massRadius (n : ℕ) (r p : ℝ) : ℝ := root n (mass n r p)
def volumeRadius (n : ℕ) (r p s : ℝ) : ℝ := root (n+2) (volume n r p s)
def areaRadius (n : ℕ) (r p : ℝ) : ℝ := root (n+1) (area n r p)

/-- Left step, after removing the common scale. -/
def TV (n : ℕ) (p s : ℝ) : Prop := boost n s ^ n ≤ p ^ 2
/-- Right step, the reverse isoperimetric inequality. -/
def RI (n : ℕ) (p s : ℝ) : Prop := p ≤ boost n s ^ (n+1)

lemma boost_pos (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < boost n s := by
  unfold boost
  positivity

lemma total_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ total x :=
  sum_nonneg fun i _ => hx i

lemma factor_pos {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 < factor x :=
  prod_pos fun i _ => by linarith [hx i]

lemma root_le_iff {u v : ℝ} {d e : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hd : d ≠ 0) (he : e ≠ 0) :
    root d u ≤ root e v ↔ u ^ e ≤ v ^ d := by
  unfold root
  rw [← pow_le_pow_iff_left₀ (rpow_nonneg hu.le _) (rpow_nonneg hv.le _) (mul_ne_zero hd he),
    pow_mul, rpow_inv_natCast_pow hu.le hd, mul_comm d e, pow_mul,
    rpow_inv_natCast_pow hv.le he]

/-- Eliminate all real roots and the horizon scale in the mass-volume comparison. -/
theorem volume_le_mass_iff {n : ℕ} {r p s : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp : 0 < p) (hs : 0 ≤ s) :
    volumeRadius n r p s ≤ massRadius n r p ↔ TV n p s := by
  have hb := boost_pos n hs
  unfold volumeRadius massRadius volume mass TV
  rw [root_le_iff (by positivity) (by positivity) (by omega) hn.ne',
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n+2) n,
      pow_add p n 2, ← mul_assoc]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- Eliminate the roots in the volume-area comparison, keeping thermodynamic V. -/
theorem area_le_volume_iff {n : ℕ} {r p s : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hs : 0 ≤ s) :
    areaRadius n r p ≤ volumeRadius n r p s ↔ RI n p s := by
  have hb := boost_pos n hs
  unfold areaRadius volumeRadius area volume RI
  rw [root_le_iff (by positivity) (by positivity) (by omega) (by omega),
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n+1) (n+2),
      pow_succ p (n+1), ← mul_assoc]
  exact mul_le_mul_iff_right₀ (by positivity)

theorem area_le_mass_iff {n : ℕ} {r p : ℝ} (hn : 0 < n) (hr : 0 < r) (hp : 0 < p) :
    areaRadius n r p ≤ massRadius n r p ↔ 1 ≤ p := by
  unfold areaRadius massRadius area mass
  rw [root_le_iff (by positivity) (by positivity) (by omega) hn.ne',
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n+1) n,
      pow_succ p n, ← mul_assoc, le_mul_iff_one_le_right (by positivity)]

/-- A one-spin state minimizes the product at fixed total squared rotation. -/
theorem one_add_total_le_factor {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    1 + total x ≤ factor x := by
  unfold total factor
  suffices h : ∀ s : Finset ι, 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1+x i) from h univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hsum : 0 ≤ ∑ j ∈ s, x j := sum_nonneg fun j _ => hx j
    have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+x i by linarith [hx i])
    nlinarith [mul_nonneg (hx i) hsum]

/-- Logarithmic tangent inequality for a padded list of 1+xᵢ. -/
theorem reverse_isoperimetric {n : ℕ} {x : ι → ℝ}
    (hc : Fintype.card ι ≤ n+1) (hx : ∀ i, 0 ≤ x i) :
    RI n (factor x) (total x) := by
  let b := boost n (total x)
  have hb : 0 < b := boost_pos n (total_nonneg hx)
  have hcard : (Fintype.card ι : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hc
  have hbase := log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [log_inv] at hbase
  have hterm : ∀ i, log (1+x i) - log b ≤ b⁻¹ - 1 + x i * b⁻¹ := by
    intro i
    have hi : 0 < 1+x i := by linarith [hx i]
    have h := log_le_sub_one_of_pos (div_pos hi hb)
    rw [log_div hi.ne' hb.ne', div_eq_mul_inv] at h
    linarith
  have hsum := sum_le_sum (s := univ) fun i _ => hterm i
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, ← sum_mul] at hsum
  have he : ((n:ℝ)+1) * (b⁻¹-1) + total x * b⁻¹ = 0 := by
    have h : ((n:ℝ)+1) * b = (n:ℝ)+1+total x := by
      unfold b boost
      field_simp
    field_simp
    linarith
  have hpad := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hcard)
  unfold RI
  rw [← log_le_log_iff (factor_pos hx) (pow_pos hb _), log_pow]
  unfold factor
  rw [log_prod (fun i _ => (show 0 < 1+x i by linarith [hx i]).ne')]
  push_cast
  change _ ≤ ((n:ℝ)+1) * log b
  change _ + total x * b⁻¹ = (0:ℝ) at he
  unfold total at he
  linarith

end MP
