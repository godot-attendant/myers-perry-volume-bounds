module

public import MP.Phase

/-!
# Continuous redistribution without crossing zero temperature

For a nonnegative vector choose a largest component, and move the same
fraction of every other component into it. This keeps the sum constant
and the temperature factor no smaller. Consequently every product between
the one-spin minimum and the initial product is attained at positive T.
-/
@[expose] public section

noncomputable section
namespace MP
open Finset Set Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def concentrate (x : ι → ℝ) (j : ι) (t : ℝ) (i : ι) : ℝ :=
  (1-t)*x i + if i = j then t*total x else 0

lemma concentrate_total (x : ι → ℝ) (j : ι) (t : ℝ) :
    total (concentrate x j t) = total x := by
  simp [total, concentrate, sum_add_distrib, ← mul_sum]
  ring

lemma concentrate_zero (x : ι → ℝ) (j : ι) : concentrate x j 0 = x := by
  ext i
  simp [concentrate]

lemma concentrate_one (x : ι → ℝ) (j : ι) :
    factor (concentrate x j 1) = 1+total x := by
  simp [factor, concentrate, apply_ite (fun a : ℝ => 1+a)]

lemma concentrate_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∀ i, 0 ≤ concentrate x j t i := by
  intro i
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx i)) ?_
  split
  · exact mul_nonneg ht.1 (total_nonneg hx)
  · exact le_rfl

lemma heat_compare {x z : ι → ℝ} {j : ι} (n : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) (hmax : ∀ i, x i ≤ x j)
    (h : ∀ i, i ≠ j → z i ≤ x i) (he : total z = total x) :
    heat n x ≤ heat n z := by
  have hi : ∀ i, z i/(1+z i) - x i/(1+x i) ≤ (z i-x i)/(1+x j)^2 := by
    intro i
    have hx' := hx i
    have hz' := hz i
    have hj := hx j
    have hab : z i/(1+z i) - x i/(1+x i) ≤ (z i-x i)/(1+x i)^2 := by
      field_simp
      nlinarith [sq_nonneg (z i-x i)]
    apply hab.trans
    by_cases hij : i = j
    · exact le_of_eq (by rw [hij])
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (hmax i) 1) _) (sub_nonpos.mpr (h i hij))
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib] at hs
  unfold total at he
  rw [he, sub_self, zero_div] at hs
  unfold heat
  linarith

lemma concentrate_warm {x : ι → ℝ} (n : ℕ) (hx : ∀ i, 0 ≤ x i)
    {j : ι} (hj : ∀ i, x i ≤ x j) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    heat n x ≤ heat n (concentrate x j t) := by
  apply heat_compare n hx (concentrate_nonneg hx j ht) hj _ (concentrate_total _ _ _)
  intro i hij
  simp only [concentrate, ite_eq_right hij, add_zero]
  nlinarith [mul_nonneg ht.1 (hx i)]

/-- The physical image of the squared product at fixed total is an interval. -/
theorem Allowed.between {n k : ℕ} {s : ℝ} {x : Option (Fin k) → ℝ}
    (ha : Allowed n s x) {b : ℝ} (hlo : (1+s)^2 ≤ b) (hhi : b ≤ factor x ^ 2) :
    ∃ y : Option (Fin k) → ℝ, Allowed n s y ∧ factor y ^ 2 = b := by
  obtain ⟨j,_,hmax⟩ := exists_max_image univ x univ_nonempty
  have hj : ∀ i, x i ≤ x j := fun i => hmax i (mem_univ _)
  let f := fun t => factor (concentrate x j t)^2
  have hf : Continuous f := by
    unfold f factor concentrate
    refine Continuous.pow (continuous_finsetProd _ ?_) 2
    intro i _
    by_cases hi : i = j
    · simp only [ite_eq_left hi]
      fun_prop
    · simp only [ite_eq_right hi]
      fun_prop
  have he : b ∈ Icc (f 1) (f 0) := by
    dsimp [f]
    rw [concentrate_zero, concentrate_one, ha.2.1]
    exact ⟨hlo,hhi⟩
  obtain ⟨t,ht,hb⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn he
  exact ⟨concentrate x j t,⟨concentrate_nonneg ha.1 j ht,
    (concentrate_total _ _ _).trans ha.2.1,
    ha.2.2.trans_le (concentrate_warm n ha.1 hj ht)⟩,hb⟩

theorem pass_on_boundary {n k : ℕ} {s : ℝ} (hp : CanPass n k s) (hf : CanFail n k s) :
    ∃ x : Option (Fin k) → ℝ, Allowed n s x ∧ factor x ^ 2 = boost n s ^ n := by
  obtain ⟨x,hx,ht⟩ := hp
  obtain ⟨y,hy,hv⟩ := hf
  have hs : 0 ≤ s := hy.2.1 ▸ total_nonneg hy.1
  have hmin := one_add_total_le_factor hy.1
  rw [hy.2.1] at hmin
  exact hx.between ((pow_le_pow_left₀ (by positivity) hmin 2).trans (lt_of_not_ge hv).le) ht

end MP
