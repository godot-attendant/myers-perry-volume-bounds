module

public import MP.Threshold
public import MP.Witness

/-! Dimensional classification, extremal distributions and sharp uniform bounds. -/
@[expose] public section

noncomputable section
namespace MP
open Finset Real

variable {ι : Type*} [Fintype ι]

theorem six_cut : IsCut 3 (26 + 6 * √21) := by
  obtain ⟨c,h⟩ := exists_cut (n:=3) le_rfl
  have hpos : (0:ℝ) < 26+6*√21 := by positivity
  have he : 26 + 6 * √21 = c := by
    rw [← h.equality hpos]
    norm_num [boost]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
    linear_combination ((27:ℝ)/8 * √21 + 117/8) * hs
  rwa [he]

theorem seven_cut : IsCut 4 15 := by
  obtain ⟨c,h⟩ := exists_cut (n:=4) (by decide)
  have he : (15:ℝ) = c := (h.equality (by norm_num)).mp (by norm_num [boost])
  rwa [he]

theorem nine_cut : IsCut 6 7 := by
  obtain ⟨c,h⟩ := exists_cut (n:=6) (by decide)
  have he : (7:ℝ) = c := (h.equality (by norm_num)).mp (by norm_num [boost])
  rwa [he]

/-- Single spin, full positive real domain. The zero-spin equality is separate. -/
theorem single_classification {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℝ, IsCut n c ∧ ∀ r a : ℝ, 0 < r →
      let x := spin r a
      0 < temperature n r x ∧
      (∀ y, 0 < y → (radial n a y = mass n r (1+x) ↔ y=r)) ∧
      areaRadius n r (1+x) ≤ volumeRadius n r (1+x) x ∧
      (volumeRadius n r (1+x) x ≤ massRadius n r (1+x) ↔ x ≤ c) := by
  obtain ⟨c,hc⟩ := exists_cut hn
  refine ⟨c,hc,?_⟩
  intro r a hr x
  have h := single_physical hn hr a
  have hx : 0 ≤ x := sq_nonneg _
  have hp : 0 < 1+x := by linarith
  refine ⟨h.2.2,h.2.1, (area_le_volume_iff hr hp hx).mpr ?_, ?_⟩
  · have hh := reverse_isoperimetric (n:=n) (x:=fun _ : Unit => x)
      (by simp) (fun _ => hx)
    simpa [factor, total] using hh
  · rw [volume_le_mass_iff (by omega) hr hp hx, hc.criterion hx]

/-- A non-extremal, singly rotating violation exists in every dimension D ≥ 6. -/
theorem reversal_every_high_dimension {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃ a : ℝ, let x := spin r a
      0 < a ∧ 0 < temperature n r x ∧
      (∀ y, 0 < y → (radial n a y = mass n r (1+x) ↔ y=r)) ∧
      areaRadius n r (1+x) < massRadius n r (1+x) ∧
      massRadius n r (1+x) < volumeRadius n r (1+x) x := by
  obtain ⟨c,hc,h⟩ := single_classification hn
  have hp := (turn_pos hn).trans hc.beyond
  let a := r * √(c+1)
  have he : spin r a = c+1 := by
    unfold spin a
    rw [mul_div_cancel_left₀ _ hr.ne', sq_sqrt (by positivity)]
  have ha := h r a hr
  have hlt : c < spin r a := by rw [he]; linarith
  refine ⟨a, by unfold a; positivity, ha.1, ha.2.1, ?_, lt_of_not_ge (mt ha.2.2.2.mp hlt.not_ge)⟩
  have hx : 1 < 1 + spin r a := by linarith
  rw [← not_le]
  unfold massRadius areaRadius mass area
  have hp' : 0 < 1+spin r a := by linarith
  rw [root_le_iff (by positivity) (by positivity) (by omega) (by omega),
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n+1) n,
      mul_le_mul_iff_right₀ (by positivity), not_le]
  exact pow_right_strictMono₀ hx (by omega : n < n+1)

/-- Multiplying the one-coordinate bounds is stronger than using the total alone. -/
theorem tensorize {n : ℕ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, TV n (1+x i) (x i)) : TV n (factor x) (total x) := by
  let y := fun i => x i / ((n:ℝ)+1)
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx i) (by positivity)
  have ha : boost n (total x) ≤ ∏ i, boost n (x i) := by
    have he : total y = total x / ((n:ℝ)+1) := by unfold total y; rw [sum_div]
    have hl := one_add_total_le_factor hy
    rw [he] at hl
    exact hl
  unfold TV factor
  calc
    _ ≤ (∏ i, boost n (x i))^n := pow_le_pow_left₀ (boost_pos n (total_nonneg hx)).le ha n
    _ ≤ _ := by
      rw [← prod_pow, ← prod_pow]
      exact prod_le_prod₀ (fun i _ => (pow_pos (boost_pos n (hx i)) _).le) (fun i _ => h i)

theorem low_dimensions_all_spins {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 2)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : TV n (factor x) (total x) :=
  tensorize hx fun i => low_dim hn hu (hx i)

theorem IsCut.box {n : ℕ} {c : ℝ} (hc : IsCut n c) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ c) : TV n (factor x) (total x) :=
  tensorize hx fun i => (hc.criterion (hx i)).mpr (hu i)

theorem IsCut.large_axis {n : ℕ} {c : ℝ} (hc : IsCut n c) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (h : ¬ TV n (factor x) (total x)) :
    ∃ i, c < x i := by
  by_contra! hall
  exact h (hc.box hx hall)

theorem IsCut.sharp_box (ι : Type*) [Fintype ι] [Nonempty ι] {n : ℕ} {c s : ℝ}
    (hn : 3 ≤ n) (hc : IsCut n c) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ s) → TV n (factor x) (total x)) ↔ s ≤ c := by
  classical
  constructor
  · intro h
    by_contra! hsc
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hs := ((turn_pos hn).trans hc.beyond).trans hsc
    let x : ι → ℝ := fun i => if i = j then s else 0
    have hh := h x (by intro i; unfold x; split <;> linarith)
      (by intro i; unfold x; split <;> linarith)
    have hp : factor x = 1+s := by simp [factor, x, apply_ite (fun z : ℝ => 1+z)]
    have ht : total x = s := by simp [total, x]
    rw [hp, ht, hc.criterion hs.le] at hh
    exact hsc.not_ge hh
  · intro h x hx hu
    exact hc.box hx fun i => (hu i).trans h

theorem IsCut.sharp_total (ι : Type*) [Fintype ι] [Nonempty ι] {n : ℕ} {c s : ℝ}
    (hc : IsCut n c) (hs : 0 ≤ s) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → total x = s → TV n (factor x) s) ↔ s ≤ c := by
  classical
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty ι›
    let x : ι → ℝ := fun i => if i = j then s else 0
    have hh := h x (by intro i; unfold x; split <;> linarith) (by simp [total, x])
    have hp : factor x = 1+s := by simp [factor, x, apply_ite (fun z : ℝ => 1+z)]
    rwa [hp, hc.criterion hs] at hh
  · intro h x hx he
    rw [← he]
    exact hc.box hx fun i =>
      (single_le_sum (s:=univ) (f:=x) (fun j _ => hx j) (mem_univ i)).trans (he.le.trans h)

end MP
