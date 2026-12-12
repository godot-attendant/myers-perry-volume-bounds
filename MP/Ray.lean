module

public import MP.Basic

/-!
# A single interval of failure along every spin ray

Let xᵢ = uᵢ t, ∑uᵢ = 1. The rescaled derivative G(t) = (n+1+t)² F'(t)
of the logarithmic margin has monotone secant slopes. This avoids counting
roots of polynomials whose degree grows with dimension.
-/
@[expose] public section

noncomputable section
namespace MP
open Finset Real
variable {ι : Type*} [Fintype ι]

def ray (u : ι → ℝ) (t : ℝ) (i : ι) := u i * t

def margin (n : ℕ) (u : ι → ℝ) (t : ℝ) : ℝ :=
  2 * ∑ i, log (1 + u i * t) - (n:ℝ) * log (boost n t)

def G (n : ℕ) (u : ι → ℝ) (t : ℝ) : ℝ :=
  2 * ∑ i, u i * ((n:ℝ)+1+t)^2 / (1 + u i*t) - n*((n:ℝ)+1+t)

def secant (n : ℕ) (u : ι → ℝ) (a b : ℝ) : ℝ :=
  2 * (∑ i, (1 - (1 - ((n:ℝ)+1)*u i)^2 / ((1+u i*a)*(1+u i*b)))) - n

omit [Fintype ι] in
lemma ray_nonneg {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ ray u t i := fun i => mul_nonneg (hu i) ht

lemma ray_total {u : ι → ℝ} (hu : total u = 1) (t : ℝ) : total (ray u t) = t := by
  unfold total ray
  rw [← sum_mul, show ∑ i, u i = 1 from hu, one_mul]

lemma margin_as_log (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) :
    margin n u t = log (factor (ray u t)^2) - log (boost n t ^ n) := by
  unfold margin factor
  rw [log_pow, log_pow, log_prod (fun i _ =>
    (show 0 < 1+ray u t i by linarith [ray_nonneg hu ht i]).ne')]
  norm_num [ray]

theorem ray_criterion {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : total u = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    TV n (factor (ray u t)) (total (ray u t)) ↔ 0 ≤ margin n u t := by
  unfold TV
  rw [ray_total hs, margin_as_log n hu ht, sub_nonneg,
    log_le_log_iff (pow_pos (boost_pos n ht) _) (pow_pos (factor_pos (ray_nonneg hu ht)) _)]

@[simp] lemma margin_zero (n : ℕ) (u : ι → ℝ) : margin n u 0 = 0 := by
  simp [margin, boost]

lemma deriv_margin (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (margin n u) (G n u t / ((n:ℝ)+1+t)^2) t := by
  have hi : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun y => log (1+u i*y))
      (u i / (1 + u i*t)) t := by
    intro i _
    have h := (hasDerivAt_id' t).const_mul (u i)
    rw [mul_one] at h
    exact (h.const_add 1).log (by dsimp; nlinarith [hu i])
  have hb := ((hasDerivAt_id' t).div_const ((n:ℝ)+1)).const_add (1:ℝ)
  have h := ((HasDerivAt.fun_sum hi).const_mul 2).sub
    ((hb.log (boost_pos n ht).ne').const_mul (n:ℝ))
  convert h using 1
  · rfl
  have he : (∑ i, u i * ((n:ℝ)+1+t)^2 / (1+u i*t)) =
      (∑ i, u i / (1+u i*t)) * ((n:ℝ)+1+t)^2 := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  unfold G
  rw [he]
  have hp := (boost_pos n ht).ne'
  unfold boost at hp
  generalize (∑ i, u i / (1 + u i*t)) = R
  field_simp

lemma secant_identity (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G n u b - G n u a = (b-a)*secant n u a b := by
  have h : ∀ i : ι,
      u i*((n:ℝ)+1+b)^2/(1+u i*b) - u i*((n:ℝ)+1+a)^2/(1+u i*a) =
      (b-a)*(1 - (1 - ((n:ℝ)+1)*u i)^2 / ((1+u i*a)*(1+u i*b))) := by
    intro i
    have hi := hu i
    field_simp
    ring
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum] at hh
  unfold G secant
  linarith

lemma secant_strict {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : total u = 1) (hc : Fintype.card ι < n+1)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    secant n u a b < secant n u b c := by
  have hb := ha.trans hab.le
  have hc' := hb.trans hbc.le
  have hex : ∃ i, 1 < ((n:ℝ)+1)*u i := by
    by_contra! h
    have hh := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [← mul_sum, show ∑ i, u i = 1 from hs, sum_const, card_univ, nsmul_eq_mul] at hh
    have hh' : (Fintype.card ι : ℝ) < (n:ℝ)+1 := by exact_mod_cast hc
    linarith
  unfold secant
  rw [sub_lt_sub_iff_right]
  refine mul_lt_mul_of_pos_left (sum_lt_sum ?_ ?_) (by norm_num)
  · intro i _
    have hi := hu i
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
      rw [mul_comm (1+u i*b) (1+u i*c)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  · obtain ⟨i,hi⟩ := hex
    have hi' : 0 < u i := lt_of_le_of_ne (hu i) (by intro he; rw [← he] at hi; linarith)
    refine ⟨i,mem_univ i,sub_lt_sub_left ?_ _⟩
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (by linarith)) (by positivity) (by
      rw [mul_comm (1+u i*b) (1+u i*c)]
      exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity))

lemma secant_upper (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    secant n u a b ≤ 2 * (Fintype.card ι : ℝ) - n := by
  have h : ∀ i, 1 - (1 - ((n:ℝ)+1)*u i)^2 / ((1+u i*a)*(1+u i*b)) ≤ 1 := by
    intro i
    have hi := hu i
    exact sub_le_self _ (by positivity)
  have hs := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  unfold secant
  linarith

/-- An exact two-point mean value statement with all sign factors exposed. -/
lemma margin_mvt (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧
      G n u t = (margin n u b - margin n u a) * (((n:ℝ)+1+t)^2 / (b-a)) := by
  have h : ∀ t ∈ Set.Icc a b, HasDerivAt (margin n u) (G n u t / ((n:ℝ)+1+t)^2) t :=
    fun _ ht => deriv_margin n hu (ha.trans ht.1)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (margin n u)
    (fun t => G n u t / ((n:ℝ)+1+t)^2) hab
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Set.Ioo_subset_Icc_self ht))
  have h0 := ha.trans ht.1.le
  have he' := (div_eq_iff (by positivity : ((n:ℝ)+1+t)^2 ≠ 0)).mp he
  exact ⟨t,ht.1,ht.2,he'.trans (by ring)⟩

theorem no_three_crossings {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : total u = 1) (hc : Fintype.card ι < n+1)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hl : margin n u x ≤ 0) (hr : margin n u z ≤ 0) : margin n u y < 0 := by
  by_contra! hm
  obtain ⟨a,ha,hax,hga⟩ := margin_mvt n hu le_rfl hx
  obtain ⟨b,hxb,hby,hgb⟩ := margin_mvt n hu hx.le hxy
  obtain ⟨c,hyc,hcz,hgc⟩ := margin_mvt n hu (hx.trans hxy).le hyz
  rw [margin_zero, sub_zero] at hga
  have hb := hx.trans hxb
  have hcp := (hx.trans hxy).trans hyc
  have ga : G n u a ≤ 0 := hga.le.trans (mul_nonpos_of_nonpos_of_nonneg hl
    (div_nonneg (sq_nonneg _) (by linarith)))
  have gb : 0 ≤ G n u b := by
    rw [hgb]
    exact mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by linarith))
  have gc : G n u c ≤ 0 := hgc.le.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (div_nonneg (sq_nonneg _) (by linarith)))
  have ab := secant_identity n hu ha.le hb.le
  have bc := secant_identity n hu hb.le hcp.le
  have s1 : 0 ≤ secant n u a b := nonneg_of_mul_nonneg_right (by rw [← ab]; linarith)
    (by linarith : 0 < b-a)
  have s2 := s1.trans_lt (secant_strict hu hs hc ha.le (hax.trans hxb) (hby.trans hyc))
  linarith [mul_pos (show 0 < c-b by linarith) s2]

/-- If there are at most n/2 axes, even a return to equality is impossible. -/
theorem no_return {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hc : 2 * Fintype.card ι ≤ n)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hl : margin n u x < 0) :
    margin n u y < margin n u x := by
  obtain ⟨a,ha,hax,hga⟩ := margin_mvt n hu le_rfl hx
  obtain ⟨b,hxb,hby,hgb⟩ := margin_mvt n hu hx.le hxy
  rw [margin_zero, sub_zero] at hga
  have hb := hx.trans hxb
  have ga : G n u a < 0 := by rw [hga]; exact mul_neg_of_neg_of_pos hl (by positivity)
  have h1 := secant_upper n hu ha.le hb.le
  have hc' : 2 * (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hc
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hax.trans hxb).le)
    (by linarith : secant n u a b ≤ 0)
  rw [← secant_identity n hu ha.le hb.le] at h2
  by_contra! h
  have gb : 0 ≤ G n u b := by
    rw [hgb]
    exact mul_nonneg (sub_nonneg.mpr h) (div_nonneg (sq_nonneg _) (by linarith))
  linarith

end MP
