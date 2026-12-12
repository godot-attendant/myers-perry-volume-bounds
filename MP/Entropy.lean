module

public import MP.Deform

/-!
# Failure of local upper support at fixed ADM mass

Every candidate affine upper bound on entropy as a function of angular momenta
is violated by a nearby positive-temperature solution of the same mass.
This statement concerns thermodynamics only. No mode of a spacetime PDE is assumed.
-/
@[expose] public section

noncomputable section
namespace MP
open Real Finset Filter Topology
variable {ι : Type*} [Fintype ι]

lemma violation_large {n : ℕ} (hn : 3 ≤ n) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hv : ¬ TV n (factor x) (total x)) :
    ∃ i, (n:ℝ) < ((n:ℝ)-2) * x i := by
  obtain ⟨c,hc⟩ := exists_cut hn
  obtain ⟨i,hi⟩ := hc.large_axis hx hv
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h := (div_lt_iff₀ (by linarith : 0 < (n:ℝ)-2)).mp (hc.beyond.trans hi)
  exact ⟨i, by linarith⟩

/-- The nonstatic equality boundary still has a large rotation parameter.
If all entries are below the cut, the product contains a strict factor. -/
theorem IsCut.large_axis_of_le {n : ℕ} {c : ℝ} (hc : IsCut n c) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : 0 < total x)
    (hv : factor x ^ 2 ≤ boost n (total x) ^ n) : ∃ i, c ≤ x i := by
  by_contra! hall
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! hn
    exact hs.not_ge (sum_nonpos fun i _ => hn i)
  have hstrict : boost n (x j) ^ n < (1+x j)^2 := by
    refine lt_of_le_of_ne ((hc.criterion (hx j)).mpr (hall j).le) ?_
    intro he
    exact (hc.below (x j) hj (hall j)).ne' ((profile_zero_iff (hx j)).mpr he)
  let y := fun i => x i / ((n:ℝ)+1)
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx i) (by positivity)
  have ha : boost n (total x) ≤ ∏ i, boost n (x i) := by
    have he : total y = total x / ((n:ℝ)+1) := by unfold total y; rw [sum_div]
    have hl := one_add_total_le_factor hy
    rw [he] at hl
    exact hl
  apply hv.not_gt
  refine lt_of_le_of_lt (pow_le_pow_left₀ (boost_pos n hs.le).le ha n) ?_
  unfold factor
  rw [← prod_pow, ← prod_pow]
  exact prod_lt_prod₀ (fun i _ => pow_pos (boost_pos n (hx i)) _)
    (fun i _ => (hc.criterion (hx i)).mpr (hall i).le) ⟨j, mem_univ _, hstrict⟩

def planeAlong (n : ℕ) (p y : ι → ℝ) (i : ι) (t : ℝ) :=
  (intercept p y + p i * y i * t) / ratio n (squares y i) t

@[simp] lemma plane_initial (n : ℕ) (p y : ι → ℝ) (i : ι) :
    planeAlong n p y i 0 = intercept p y := by simp [planeAlong]

lemma plane_deriv (n : ℕ) (p y : ι → ℝ) (i : ι) :
    HasDerivAt (planeAlong n p y i)
      (p i * y i - intercept p y * (2 * q (squares y i) / (n:ℝ))) 0 := by
  have hlin := ((hasDerivAt_id' (0:ℝ)).const_mul (p i*y i)).const_add (intercept p y)
  have h := hlin.div (ratio_deriv n (squares y i)) (by simp)
  convert h using 1
  · rfl
  simp

lemma plane_contact {n : ℕ} (hn : 3 ≤ n) (p y : ι → ℝ)
    (h : ∀ i, IsLocalMax (planeAlong n p y i) 0) :
    intercept p y * heat n (squares y) = n := by
  have hi : ∀ i, p i * y i = intercept p y * (2*q (squares y i) / (n:ℝ)) :=
    fun i => sub_eq_zero.mp ((h i).hasDerivAt_eq_zero (plane_deriv n p y i))
  have he := sum_congr (s₁:=univ) rfl (fun j _ => hi j)
  rw [← mul_sum, ← sum_div, ← mul_sum] at he
  have hnn : 0 < (n:ℝ) := by positivity
  have hs : intercept p y - 1 = intercept p y * (2 * (∑ i, q (squares y i)) / (n:ℝ)) := by
    exact (show intercept p y - 1 = ∑ i, p i * y i by simp [intercept]).trans he
  rw [← mul_div_assoc, eq_div_iff hnn.ne'] at hs
  unfold heat
  unfold q at hs
  linarith

/-- The proof works for *all* candidate supporting planes, without assuming
differentiability of the implicitly defined horizon as a function of J. -/
lemma no_contact {n : ℕ} (hn : 3 ≤ n) {y : ι → ℝ} (ht : 0 < heat n (squares y))
    (hlarge : ∃ i, (n:ℝ) < ((n:ℝ)-2) * squares y i) (p : ι → ℝ) :
    ∃ i, ¬ IsLocalMax (planeAlong n p y i) 0 := by
  by_contra! h
  have hB : 0 < intercept p y := by
    have hcontact := plane_contact hn p y h
    have hnp : 0 < (n:ℝ) := by positivity
    exact pos_of_mul_pos_left (hcontact.symm ▸ hnp) ht.le
  obtain ⟨i,hi⟩ := hlarge
  have he := sub_eq_zero.mp ((h i).hasDerivAt_eq_zero (plane_deriv n p y i))
  have hloc : ∀ᶠ t in 𝓝 (0:ℝ), planeAlong n p y i t ≤ planeAlong n p y i 0 := h i
  obtain ⟨ε,hε,hne⟩ := Metric.eventually_nhds_iff.mp hloc
  let t := ε/2
  have htp : 0 < t := by unfold t; positivity
  have hte : dist t 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos htp]; unfold t; linarith
  have hle := hne hte
  rw [plane_initial] at hle
  unfold planeAlong at hle
  rw [div_le_iff₀ (ratio_pos n (squares_nonneg y i) t), he] at hle
  have hstrict := mul_lt_mul_of_pos_left (ratio_lt_tangent hn (squares_nonneg y i) hi htp) hB
  linarith

variable [DecidableEq ι]

lemma score_tilt (n : ℕ) (p y : ι → ℝ) (i : ι) (t r : ℝ) :
    score p (tilt y i t) (newRadius n r y i t) = r * planeAlong n p y i t := by
  rw [score_eq, intercept_tilt]
  unfold newRadius planeAlong
  ring

/-- Quantified non-concavity certificate in reduced variables. The parameter t may be
arbitrarily small in absolute value. Both the mass constraint and the improved score
are exact. Angular variables are the signed y = a/r₊. -/
theorem no_local_support_of_axis {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {y : ι → ℝ} (ht : 0 < heat n (squares y))
    (hlarge : ∃ i, (n:ℝ) < ((n:ℝ)-2) * squares y i) (p : ι → ℝ) :
    ∃ i, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧
      let z := tilt y i t
      let s := newRadius n r y i t
      0 < s ∧ 0 < heat n (squares z) ∧ Outer n (squares z) ∧
      mass n s (factor (squares z)) = mass n r (factor (squares y)) ∧
      score p y r < score p z s := by
  obtain ⟨i,hi⟩ := no_contact hn ht hlarge p
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < heat n (squares (tilt y i t)) :=
    (heat_tilt_cont n y i).continuousAt.eventually (lt_mem_nhds (by simpa using ht))
  obtain ⟨δ,hδ,hheat⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨i,?_⟩
  intro ε hε
  have hf := not_eventually.mp (show ¬ (∀ᶠ t in 𝓝 (0:ℝ),
    planeAlong n p y i t ≤ planeAlong n p y i 0) from hi)
  have hrad : ∀ᶠ t in 𝓝 (0:ℝ), dist t 0 < min ε δ :=
    Metric.ball_mem_nhds _ (lt_min hε hδ)
  obtain ⟨t,hgt,hd⟩ := (hf.and_eventually hrad).exists
  have htp := hheat (lt_min_iff.mp hd).2
  have hne : t ≠ 0 := by intro he; rw [he] at hgt; exact hgt le_rfl
  rw [Real.dist_eq,sub_zero] at hd
  refine ⟨t,abs_pos.mpr hne,(lt_min_iff.mp hd).1,div_pos hr (ratio_pos n (squares_nonneg y i) t),
    htp,outer_of_heat (squares_nonneg _) htp,mass_tilt (by omega) _ _ _ _,?_⟩
  rw [score_tilt, score_eq]
  rw [plane_initial] at hgt
  exact mul_lt_mul_of_pos_left (lt_of_not_ge hgt) hr

/-- A strict violation of the proposed ordering precludes local support. -/
theorem no_local_support {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {y : ι → ℝ} (ht : 0 < heat n (squares y))
    (hv : ¬ TV n (factor (squares y)) (total (squares y))) (p : ι → ℝ) :
    ∃ i, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧
      let z := tilt y i t
      let s := newRadius n r y i t
      0 < s ∧ 0 < heat n (squares z) ∧ Outer n (squares z) ∧
      mass n s (factor (squares z)) = mass n r (factor (squares y)) ∧
      score p y r < score p z s :=
  no_local_support_of_axis hn hr ht (violation_large hn (squares_nonneg y) hv) p

/-- This includes every nonstatic equality, even with multiple spins. -/
theorem no_local_support_of_le {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {y : ι → ℝ} (ht : 0 < heat n (squares y))
    (hs : 0 < total (squares y))
    (hv : factor (squares y) ^ 2 ≤ boost n (total (squares y)) ^ n) (p : ι → ℝ) :
    ∃ i, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧
      let z := tilt y i t
      let s := newRadius n r y i t
      0 < s ∧ 0 < heat n (squares z) ∧ Outer n (squares z) ∧
      mass n s (factor (squares z)) = mass n r (factor (squares y)) ∧
      score p y r < score p z s := by
  obtain ⟨c,hc⟩ := exists_cut hn
  obtain ⟨i,hi⟩ := hc.large_axis_of_le (squares_nonneg y) hs hv
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h := (div_lt_iff₀ (by linarith : 0 < (n:ℝ)-2)).mp (hc.beyond.trans_le hi)
  exact no_local_support_of_axis hn hr ht ⟨i, by linarith⟩ p

end MP
