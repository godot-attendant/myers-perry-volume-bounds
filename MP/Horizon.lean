module

public import MP.Basic

/-! Outer horizon checks for any number of spins.
Keep aᵢ fixed, and measure a possible different horizon radius in units of r₊.
The relevant reduced mass there is kⁿ ∏(1 + xᵢ/k²). -/
@[expose] public section

noncomputable section
namespace MP
open Real Finset
variable {ι : Type*} [Fintype ι]

/-- 4π r₊ T in units with G=1. -/
def heat (n : ℕ) (x : ι → ℝ) : ℝ := (n:ℝ) - 2 * ∑ i, x i / (1+x i)

/-- The radial mass function at radius k r₊, in units of r₊ⁿ. -/
def otherMass (n : ℕ) (x : ι → ℝ) (k : ℝ) : ℝ :=
  k^n * factor (fun i => x i / k^2)

def Outer (n : ℕ) (x : ι → ℝ) : Prop :=
  otherMass n x 1 = factor x ∧ ∀ k : ℝ, 1 < k → factor x < otherMass n x k

lemma log_weighted {x k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) :
    log (1+x) - 2*(x/(1+x))*log k ≤ log (1+x/k^2) := by
  have hm : 0 < 1+x := by positivity
  have he : 1/(1+x)+x/(1+x) = 1 := by field_simp
  have hb := geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1/(1+x) by positivity) (div_nonneg hx hm.le) (zero_le_one : (0:ℝ) ≤ 1)
    (show 0 ≤ 1/k^2 by positivity) he
  rw [one_rpow, one_mul] at hb
  have hl := log_le_log (rpow_pos_of_pos (by positivity) _) hb
  have hr : 1/(1+x)*1+x/(1+x)*(1/k^2) = (1+x/k^2)/(1+x) := by field_simp
  rw [hr, log_rpow (by positivity), log_div (by positivity) hm.ne',
    log_div one_ne_zero (by positivity : k^2 ≠ 0), log_one, log_pow] at hl
  push_cast at hl
  linarith

/-- Positive temperature is sufficient to exclude every larger root. -/
theorem outer_of_heat {n : ℕ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (ht : 0 < heat n x) :
    Outer n x := by
  refine ⟨by simp [otherMass], ?_⟩
  intro k hk
  have hk' : 0 < k := by linarith
  have hy : ∀ i, 0 ≤ x i / k^2 := fun i => div_nonneg (hx i) (by positivity)
  have hm := sum_le_sum (s:=univ) (fun i _ => log_weighted (hx i) hk')
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum] at hm
  have hp := mul_pos ht (log_pos hk)
  unfold heat at hp
  unfold otherMass
  rw [← log_lt_log_iff (factor_pos hx) (mul_pos (pow_pos hk' _) (factor_pos hy)),
    log_mul (by positivity) (factor_pos hy).ne', log_pow]
  unfold factor
  rw [log_prod (fun i _ => (show 0 < 1+x i by linarith [hx i]).ne'),
    log_prod (fun i _ => (show 0 < 1+x i/k^2 by linarith [hy i]).ne')]
  linarith

lemma heat_antitone {x y : ι → ℝ} (n : ℕ) (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    heat n y ≤ heat n x := by
  unfold heat
  have h : ∀ i, x i/(1+x i) ≤ y i/(1+y i) := by
    intro i
    have hi := hx i
    have hj := hi.trans (hxy i)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hxy i]
  linarith [sum_le_sum (s:=univ) fun i _ => h i]

theorem heat_of_few_spins {n : ℕ} {x : ι → ℝ}
    (hc : 2*Fintype.card ι ≤ n) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) :
    0 < heat n x := by
  cases isEmpty_or_nonempty ι with
  | inl he => simpa [heat] using hn
  | inr h =>
    obtain ⟨j⟩ := h
    have hh : ∀ i, x i/(1+x i) < 1 := by
      intro i
      have hi := hx i
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hs := sum_lt_sum (s:=univ) (fun i _ => (hh i).le) ⟨j,mem_univ _,hh j⟩
    rw [sum_const, card_univ, nsmul_eq_mul] at hs
    have hrc : 2*(Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hc
    unfold heat
    linarith

end MP
