module

public import MP.Ray
public import MP.Horizon

/-! An entirely physical re-entry example. All three tests are rational.
A sign chart proves that the bound of two positive crossings is sharp. -/
@[expose] public section

noncomputable section
namespace MP
open Real Set

variable {ι : Type*} [Fintype ι]

lemma margin_cont (n : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ContinuousOn (margin n u) (Ici 0) :=
  fun _ ht => (deriv_margin n hu ht).continuousAt.continuousWithinAt

lemma ray_strict {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs : 0 ≤ s) :
    0 < margin n u s ↔ boost n s ^ n < factor (ray u s)^2 := by
  rw [margin_as_log n hu hs, sub_pos,
    log_lt_log_iff (pow_pos (boost_pos n hs) _) (pow_pos (factor_pos (ray_nonneg hu hs)) _)]

lemma ray_weak {n : ℕ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs : 0 ≤ s) :
    margin n u s < 0 ↔ factor (ray u s)^2 < boost n s ^ n := by
  rw [margin_as_log n hu hs, sub_neg,
    log_lt_log_iff (pow_pos (factor_pos (ray_nonneg hu hs)) _) (pow_pos (boost_pos n hs) _)]

/-- Two exact crossings determine the signs everywhere on the positive axis. -/
theorem two_crossing_chart {n : ℕ} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : total u = 1) (hc : Fintype.card ι < n+1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (h1 : margin n u a = 0) (h2 : margin n u b = 0)
    (s : ℝ) (h : 0 < s) :
    (margin n u s < 0 ↔ a < s ∧ s < b) ∧
    (margin n u s = 0 ↔ s = a ∨ s = b) ∧
    (0 < margin n u s ↔ s < a ∨ b < s) := by
  have left : s < a → 0 < margin n u s := by
    intro hsa
    exact lt_of_not_ge fun h0 => (no_three_crossings hu hs hc h hsa hab h0 h2.le).ne h1
  have right : b < s → 0 < margin n u s := by
    intro hbs
    exact lt_of_not_ge fun h0 => (no_three_crossings hu hs hc ha hab hbs h1.le h0).ne h2
  have mid : a < s → s < b → margin n u s < 0 :=
    fun h1' h2' => no_three_crossings hu hs hc ha h1' h2' h1.le h2.le
  rcases lt_trichotomy s a with H | H | H
  · have := left H
    constructor
    · exact iff_of_false this.not_gt (fun z => H.not_gt z.1)
    · exact ⟨iff_of_false this.ne' (by rintro (rfl|rfl) <;> linarith),
        iff_of_true this (Or.inl H)⟩
  · subst s
    simp [h1, hab.not_gt]
  rcases lt_trichotomy s b with K | K | K
  · have := mid H K
    exact ⟨iff_of_true this ⟨H,K⟩,iff_of_false this.ne (by rintro (rfl|rfl) <;> linarith),
      iff_of_false this.not_gt (by rintro (h|h) <;> linarith)⟩
  · subst s
    simp [h2, hab.not_gt]
  · have := right K
    exact ⟨iff_of_false this.not_gt (fun z => K.not_gt z.2),
      iff_of_false this.ne' (by rintro (rfl|rfl) <;> linarith),iff_of_true this (Or.inr K)⟩

/-- A D=6 ray. Its two squared spins have ratio 485:2. -/
def demoU (i : Bool) : ℝ := if i then 485/487 else 2/487

lemma demoU_pos : ∀ i, 0 ≤ demoU i := by intro i; cases i <;> norm_num [demoU]
lemma demoU_sum : total demoU = 1 := by norm_num [total, demoU, Fintype.sum_bool]

theorem demo_physical (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 487/2) :
    0 < heat 3 (ray demoU s) ∧ Outer 3 (ray demoU s) := by
  have he : heat 3 (ray demoU (487/2)) = 4/487 := by
    norm_num [heat, ray, demoU, Fintype.sum_bool]
  have h := heat_antitone (x:=ray demoU s) (y:=ray demoU (487/2)) 3
    (ray_nonneg demoU_pos hs) (fun i => mul_le_mul_of_nonneg_left hu (demoU_pos i))
  have hpos : 0 < heat 3 (ray demoU s) := by linarith
  exact ⟨hpos,outer_of_heat (ray_nonneg demoU_pos hs) hpos⟩

theorem three_tests :
    0 < margin 3 demoU (487/4) ∧
    margin 3 demoU (4383/20) < 0 ∧
    0 < margin 3 demoU (487/2) := by
  rw [ray_strict demoU_pos (by norm_num), ray_weak demoU_pos (by norm_num),
    ray_strict demoU_pos (by norm_num)]
  norm_num [factor, ray, demoU, boost, Fintype.prod_bool]

/-- Along this ray the failure set is exactly one bounded open interval
with both endpoints at strictly positive temperature. -/
theorem physical_reentry :
    ∃ a b : ℝ, 487/4 < a ∧ a < 4383/20 ∧ 4383/20 < b ∧ b < 487/2 ∧
      (∀ s : ℝ, 0 < s →
        (margin 3 demoU s < 0 ↔ a < s ∧ s < b) ∧
        (margin 3 demoU s = 0 ↔ s = a ∨ s = b) ∧
        (0 < margin 3 demoU s ↔ s < a ∨ b < s)) ∧
      (∀ s ∈ Icc a b, 0 < heat 3 (ray demoU s) ∧ Outer 3 (ray demoU s)) := by
  obtain ⟨hl,hm,hr⟩ := three_tests
  have hf := margin_cont 3 demoU_pos
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' (by norm_num : (487:ℝ)/4 ≤ 4383/20)
    (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
    (show (0:ℝ) ∈ Icc _ _ from ⟨hm.le,hl.le⟩)
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc (by norm_num : (4383:ℝ)/20 ≤ 487/2)
    (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
    (show (0:ℝ) ∈ Icc _ _ from ⟨hm.le,hr.le⟩)
  have h1 := ha.1.lt_of_ne (by intro h; rw [← h] at ha'; linarith)
  have h2 := ha.2.lt_of_ne (by intro h; rw [h] at ha'; linarith)
  have h3 := hb.1.lt_of_ne (by intro h; rw [← h] at hb'; linarith)
  have h4 := hb.2.lt_of_ne (by intro h; rw [h] at hb'; linarith)
  exact ⟨a,b,h1,h2,h3,h4,
    two_crossing_chart demoU_pos demoU_sum (by simp) (by linarith) (h2.trans h3) ha' hb',
    fun s hs => demo_physical s (by linarith [hs.1]) (hs.2.trans h4.le)⟩

end MP
