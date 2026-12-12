module

public import MP.Basic

/-!
# A product bound with a lower constraint on the sum of reciprocals

This is the equal-weight, one-sided version needed here of the sharp
arithmetic/harmonic/geometric mean bounds of Maze and Wagner (arXiv:0910.0948,
Theorem 1.2). We give a direct proof by a supporting function with two contacts.
-/
@[expose] public section

noncomputable section
namespace MP.Means
open Real Finset

def gap (w z : ℝ) := (1-w)*(z-1) - w*(z⁻¹-1) - log z
def slope (w z : ℝ) := (z-1)*((1-w)*z-w)/z^2

lemma gap_deriv (w : ℝ) {z : ℝ} (hz : 0 < z) : HasDerivAt (gap w) (slope w z) z := by
  have he := hasDerivAt_id' z
  have h := ((((he.sub_const 1).const_mul (1-w)).sub
    (((he.inv hz.ne').sub_const 1).const_mul w))).sub (hasDerivAt_log hz.ne')
  convert h using 1
  · rfl
  unfold slope
  field_simp
  ring

lemma gap_cont (w : ℝ) : ContinuousOn (gap w) (Set.Ioi 0) :=
  fun _ hz => (gap_deriv w hz).continuousAt.continuousWithinAt

lemma support {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ w : ℝ, 0 < w ∧ gap w d = 0 ∧ ∀ z, d ≤ z → 0 ≤ gap w z := by
  let w := (d-1-log d) / (d-1+(d⁻¹-1))
  have hden : 0 < d-1+(d⁻¹-1) := by
    rw [show d-1+(d⁻¹-1) = (d-1)^2/d by field_simp; ring]
    exact div_pos (sq_pos_of_ne_zero (by linarith)) hd
  have hw : 0 < w := div_pos (sub_pos.mpr (log_lt_sub_one_of_pos hd hd1.ne)) hden
  have hg : gap w d = 0 := by
    have hh : w * (d-1+(d⁻¹-1)) = d-1-log d := div_mul_cancel₀ _ hden.ne'
    unfold gap
    linarith
  have h1 : gap w 1 = 0 := by simp [gap]
  have hcont {a b : ℝ} (ha : 0 < a) : ContinuousOn (gap w) (Set.Icc a b) :=
    (gap_cont w).mono fun _ hx => ha.trans_le hx.1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_zero (f':=slope w) hd1 (hcont hd)
    (hg.trans h1.symm) (fun _ hx => gap_deriv w (hd.trans hx.1))
  have hcp := hd.trans hc.1
  have hcl := hc.2
  have hcz : (1-w)*c-w = 0 := by
    unfold slope at he
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
      (by positivity))).resolve_left (by linarith)
  have hw' : 0 < 1-w :=
    pos_of_mul_pos_left (by linarith : 0 < (1-w)*c) hcp.le
  have incL : StrictMonoOn (gap w) (Set.Icc d c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont hd) ?_
    rw [interior_Icc]
    intro z hz
    have hz' := hd.trans hz.1
    rw [(gap_deriv w hz').deriv]
    exact div_pos (mul_pos_of_neg_of_neg (by linarith [hz.2])
      (by linarith [mul_lt_mul_of_pos_left hz.2 hw'])) (by positivity)
  have dec : StrictAntiOn (gap w) (Set.Icc c 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont hcp) ?_
    rw [interior_Icc]
    intro z hz
    have hz' := hcp.trans hz.1
    rw [(gap_deriv w hz').deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hz.2])
      (by linarith [mul_lt_mul_of_pos_left hz.1 hw'])) (by positivity)
  have incR : StrictMonoOn (gap w) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      ((gap_cont w).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) ?_
    rw [interior_Ici]
    intro z hz
    change 1 < z at hz
    have hz' := zero_lt_one.trans hz
    rw [(gap_deriv w hz').deriv]
    exact div_pos (mul_pos (by linarith)
      (by linarith [mul_lt_mul_of_pos_left (hcl.trans hz) hw'])) (by positivity)
  refine ⟨w,hw,hg,?_⟩
  intro z hz
  rcases le_total z c with h|h
  · exact hg.ge.trans (incL.monotoneOn ⟨le_rfl,hc.1.le⟩ ⟨hz,h⟩ hz)
  rcases le_total z 1 with h'|h'
  · exact h1.ge.trans (dec.antitoneOn ⟨h,h'⟩ ⟨hcl.le,le_rfl⟩ h')
  · exact h1.ge.trans (incR.monotoneOn Set.self_mem_Ici h' h')

variable {ι : Type*} [Fintype ι]

/-- A scalar that is too small already forces a strict product loss. -/
lemma drop_small {d z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hz : 0 < z) (hz' : z < d) :
    d-1-log d < z-1-log z := by
  have hlt := log_lt_sub_one_of_pos (div_pos hz hd) ((div_lt_one hd).mpr hz').ne
  rw [log_div hz.ne' hd.ne'] at hlt
  have h : z/d - 1 ≤ z-d := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz'.le) (sub_nonneg.mpr hd1)]
  linarith

theorem normalized_upper {k : ℕ} (hc : Fintype.card ι = k+1)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (hs : ∑ i, z i = d+k) (hr : d⁻¹+k < ∑ i, (z i)⁻¹) :
    ∏ i, z i < d := by
  rw [← log_lt_log_iff (prod_pos (fun i _ => hz i)) hd, log_prod (fun i _ => (hz i).ne')]
  have hsum : ∑ i, (z i - 1) = d-1 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, hc, nsmul_eq_mul]
    push_cast
    ring
  by_cases hsmall : ∃ i, z i < d
  · obtain ⟨j,hj⟩ := hsmall
    have hh := single_le_sum (s:=univ) (f:=fun i => z i - 1 - log (z i))
      (fun i _ => sub_nonneg.mpr (log_le_sub_one_of_pos (hz i))) (mem_univ j)
    rw [sum_sub_distrib, hsum] at hh
    linarith [drop_small hd hd1 (hz j) hj]
  push Not at hsmall
  have hd' : d < 1 := by
    apply hd1.lt_of_ne
    rintro rfl
    have h := sum_le_sum (s:=univ) (fun i _ => inv_le_one_of_one_le₀ (hsmall i))
    rw [sum_const,card_univ,hc,nsmul_eq_mul] at h
    push_cast at h
    rw [inv_one] at hr
    linarith
  obtain ⟨w,hw,hg,hbound⟩ := support hd hd'
  have he := sum_nonneg (s:=univ) (fun i _ => hbound _ (hsmall i))
  unfold gap at he hg
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, sum_sub_distrib,
    sum_const, card_univ, hc, nsmul_eq_mul] at he
  push_cast at he
  linarith [mul_lt_mul_of_pos_left hr hw]

/-- With fixed sum and strictly larger reciprocal sum than (a,b,...,b),
the product is strictly smaller. -/
theorem product_upper {k : ℕ} (hc : Fintype.card ι = k+1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (hs : ∑ i, y i = a+k*b) (hr : a⁻¹+k/b < ∑ i, (y i)⁻¹) :
    ∏ i, y i < a * b^k := by
  have hb := ha.trans_le hab
  let z := fun i => y i / b
  have hs' : ∑ i, z i = a/b+k := by
    unfold z
    rw [← sum_div,hs]
    field_simp
  have hr' : (a/b)⁻¹+k < ∑ i, (z i)⁻¹ := by
    have he : ∑ i, (z i)⁻¹ = b * ∑ i, (y i)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp [z,div_eq_mul_inv]
    rw [he, show (a/b)⁻¹ + k = b*(a⁻¹+k/b) by field_simp]
    exact mul_lt_mul_of_pos_left hr hb
  have he := normalized_upper hc (div_pos ha hb) ((div_le_one hb).mpr hab)
    (fun i => div_pos (hy i) hb) hs' hr'
  rw [prod_div_distrib,prod_const,card_univ,hc,pow_succ,div_lt_div_iff₀ (by positivity) hb] at he
  rw [← mul_assoc] at he
  exact lt_of_mul_lt_mul_right he hb.le

end MP.Means
