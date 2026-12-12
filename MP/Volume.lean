module

public import MP.Isentrope

/-!
# Recovering the thermodynamic volume from the constant-(S,J) pressure response

This calculation starts with Kerr–AdS area, mass, angular momentum and pressure,
without inserting a volume formula on the input side of the limit.
-/
@[expose] public section

noncomputable section
namespace MP.Adiabatic
open Real Finset Filter Topology
variable {ι : Type*} [Fintype ι]

def correct (n : ℕ) (j : ι → ℝ) (t : ℝ) :=
  1+t + 2*t/((n:ℝ)+1)*∑ i, j i*y (j i) t

@[simp] lemma correct_zero (n : ℕ) (j : ι → ℝ) : correct n j 0 = 1 := by simp [correct]

lemma correct_deriv (n : ℕ) (j : ι → ℝ) :
    HasDerivAt (correct n j) (1+2*total (squares j)/((n:ℝ)+1)) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hsum := HasDerivAt.fun_sum (u:=univ) fun i _ => (y_deriv (j i)).const_mul (j i)
  have hh := (h.const_add 1).add (((h.const_mul 2).div_const ((n:ℝ)+1)).fun_mul hsum)
  convert hh using 1
  · rfl
  simp only [zero_mul, mul_zero, zero_div, add_zero, mul_one, y_zero]
  have hs : (∑ i, j i * j i) = total (squares j) := by simp [total,squares,sq]
  rw [hs]
  ring

lemma mass_path_rewrite (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    massPath n r j =ᶠ[𝓝 (0:ℝ)] (fun t =>
      area n r (factor (squares j)) / rPath n r j t * correct n j t) := by
  filter_upwards [fixed_charges n hr j] with t ht
  have h : (∑ i, j i * y (j i) t) =
      (1+t) * ∑ i, (y (j i) t)^2 / (1-t*(y (j i) t)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hi := (ht.2.1 i).2
    calc
      _ = charge (y (j i) t) t * y (j i) t := congrArg (· * y (j i) t) hi.symm
      _ = _ := by unfold charge; ring
  unfold massPath adsMass correct
  rw [ht.2.2,h]
  ring

lemma mass_path_initial (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    massPath n r j 0 = mass n r (factor (squares j)) := by
  rw [(mass_path_rewrite n hr j).eq_of_nhds,correct_zero,rPath_zero,mul_one]
  unfold area mass
  rw [pow_succ]
  field_simp

lemma mass_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    HasDerivAt (massPath n r j)
      (volume n r (factor (squares j)) (total (squares j))/r^2) 0 := by
  have h := ((hasDerivAt_const (0:ℝ) (area n r (factor (squares j)))).div
    (rPath_deriv n r j) (by simp [hr.ne'])).fun_mul (correct_deriv n j)
  apply HasDerivAt.congr_of_eventuallyEq _ (mass_path_rewrite n hr j)
  convert h using 1
  simp only [Pi.div_apply,rPath_zero,correct_zero]
  unfold area volume boost
  rw [pow_succ r (n+1)]
  generalize total (squares j) = S
  generalize factor (squares j) = A
  field_simp
  ring

lemma quotient_limit {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hb : b ≠ 0) :
    Tendsto (fun t => (f t - f 0)/(g t - g 0)) (𝓝[≠] (0:ℝ)) (𝓝 (a/b)) := by
  apply (hf.tendsto_slope_zero.div hg.tendsto_slope_zero hb).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [Pi.div_apply,zero_add,smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero ht)

/-- Physical units (G=1). No substitution of a geometric volume. -/
def physicalMass (n : ℕ) (ω r : ℝ) (j : ι → ℝ) (t : ℝ) :=
  (((n:ℝ)+1)*ω/(16*π)) * massPath n r j t
def pressure (n : ℕ) (r : ℝ) (j : ι → ℝ) (t : ℝ) :=
  (((n:ℝ)+2)*((n:ℝ)+1)/(16*π)) * lambdaPath n r j t

theorem thermodynamic_volume (n : ℕ) (ω : ℝ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    Tendsto (fun t => (physicalMass n ω r j t - physicalMass n ω r j 0) /
      (pressure n r j t - pressure n r j 0)) (𝓝[≠] (0:ℝ))
      (𝓝 (ω / ((n:ℝ)+2) * volume n r (factor (squares j)) (total (squares j)))) := by
  have hm := (mass_deriv n hr j).const_mul (((n:ℝ)+1)*ω/(16*π))
  have hp := (lambda_deriv n hr j).const_mul (((n:ℝ)+2)*((n:ℝ)+1)/(16*π))
  have he := quotient_limit hm hp (by positivity)
  have heq : (((n:ℝ)+1)*ω/(16*π) * (volume n r (factor (squares j)) (total (squares j))/r^2)) /
      (((n:ℝ)+2)*((n:ℝ)+1)/(16*π) * (1/r^2)) =
      ω/((n:ℝ)+2) * volume n r (factor (squares j)) (total (squares j)) := by field_simp
  rw [heq] at he
  exact he

/-- At nonnegative small AdS pressure the same branch stays on the outer horizon.
An increase in the test radius introduces the additional factor 1+t k². -/
theorem outer_near_flat (n : ℕ) {j : ι → ℝ} (ht : 0 < heat n (squares j)) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → ∀ k : ℝ, 1 < k →
      (1+t) * factor (squares (fun i => y (j i) t)) <
      (1+t*k^2) * otherMass n (squares (fun i => y (j i) t)) k := by
  have hc : ContinuousAt (fun t => heat n (squares (fun i => y (j i) t))) 0 := by
    have h : ∀ i, ContinuousAt (fun t => (y (j i) t)^2 / (1+(y (j i) t)^2)) 0 := by
      intro i
      have hy := (y_deriv (j i)).continuousAt.pow 2
      exact hy.div (continuousAt_const.add hy) (by dsimp; positivity)
    have hsum : ∀ s : Finset ι, ContinuousAt
        (fun t => ∑ i ∈ s, (y (j i) t)^2 / (1+(y (j i) t)^2)) 0 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty]; exact continuousAt_const
      | @insert i s hi ih =>
        simp only [sum_insert hi]
        exact (h i).add ih
    exact continuousAt_const.sub (continuousAt_const.mul (hsum univ))
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < heat n (squares (fun i => y (j i) t)) :=
    hc.eventually (lt_mem_nhds (by simpa using ht))
  filter_upwards [hh] with t htemp
  intro ht' k hk
  have hmore : 1+t ≤ 1+t*k^2 := by
    have hks : 1 ≤ k^2 := one_le_pow₀ hk.le
    nlinarith
  have hgt := (outer_of_heat (squares_nonneg _) htemp).2 k hk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmore (factor_pos (squares_nonneg _)).le)
    (mul_lt_mul_of_pos_left hgt (by positivity))

end MP.Adiabatic
