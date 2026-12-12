module

public import MP.Phase
public import MP.Deform

/-! From the algebraic feasibility results to horizon data, plus the D=6 cubic. -/
@[expose] public section

noncomputable section
namespace MP
open Real Finset

/-- Every admissible split is realized by real rotation parameters at any
positive horizon radius, with the actual three length comparisons. -/
theorem Allowed.realize {n k : ℕ} {s r : ℝ} {x : Option (Fin k) → ℝ}
    (h : Allowed n s x) (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r) :
    ∃ a : Option (Fin k) → ℝ,
      (∀ i, spin r (a i) = x i) ∧ Outer n x ∧
      0 < heat n x / (4*π*r) ∧ 0 < mass n r (factor x) ∧
      areaRadius n r (factor x) ≤ massRadius n r (factor x) ∧
      areaRadius n r (factor x) ≤ volumeRadius n r (factor x) s ∧
      (volumeRadius n r (factor x) s ≤ massRadius n r (factor x) ↔ TV n (factor x) s) := by
  have hp := factor_pos h.1
  have hs : 0 ≤ s := h.2.1 ▸ total_nonneg h.1
  refine ⟨fun i => r*√(x i),?_,h.outer,div_pos h.2.2 (by positivity),by unfold mass; positivity,
    (area_le_mass_iff hn hr hp).mpr ?_,(area_le_volume_iff hr hp hs).mpr ?_,
    volume_le_mass_iff hn hr hp hs⟩
  · intro i
    unfold spin
    rw [mul_div_cancel_left₀ _ hr.ne',sq_sqrt (h.1 i)]
  · exact (le_add_of_nonneg_right (total_nonneg h.1)).trans (one_add_total_le_factor h.1)
  · rw [← h.2.1]
    exact reverse_isoperimetric (by simp [hk]) h.1

/-- Conditions in terms of the elementary symmetric functions s=x+y and p=xy. -/
theorem six_two_axes {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let f := fun i : Bool => if i then x else y
    let s := x+y
    let p := x*y
    (0 < heat 3 f ↔ p < s+3) ∧
    (TV 3 (factor f) (total f) ↔ (4+s)^3 ≤ 64*(1+s+p)^2) := by
  intro f s p
  constructor
  · simp only [heat,Fintype.sum_bool,f,ite_true,Bool.false_eq_true,ite_false,s,p]
    push_cast
    have he : (3:ℝ) - 2*(x/(1+x) + y/(1+y)) = (3+x+y-x*y)/((1+x)*(1+y)) := by
      field_simp
      ring
    rw [he,lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · simp [TV,boost,total,factor,f,s,p]
    constructor <;> intro h <;> linarith

/-- The six-dimensional upper endpoint is a root of a cubic with integer coefficients. -/
lemma six_cubic {v : ℝ} (hv : 1 < v) (he : Even.edge 1 v = 0) :
    let U := Even.loadAt 1 v
    U^3 - 244*U^2 - 976*U - 960 = 0 := by
  intro U
  have hv' := zero_lt_one.trans hv
  have h1 := Even.small_gt 1 hv'
  have h2 := Even.big_pos 1 hv'
  have h3 : 0 < Even.cap 1 v := by unfold Even.cap; positivity
  have hp : 0 < boost 3 U := boost_pos 3 (Even.load_pos 1 hv.le).le
  rw [Even.edge_eq_log 1 hv',sub_eq_zero] at he
  have h4 : Even.cap 1 v ^ 2 = boost 3 U ^ 3 :=
    log_injOn_pos (pow_pos h3 2) (pow_pos hp 3) he
  have hp' : Even.cap 1 v = 4+2*U := by
    unfold U Even.cap Even.loadAt Even.small Even.big
    push_cast
    field_simp
    ring
  rw [hp'] at h4
  norm_num [boost] at h4
  linarith

theorem six_cubic_unique {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h1 : u^3-244*u^2-976*u-960 = 0) (h2 : v^3-244*v^2-976*v-960 = 0) : u = v := by
  have hmono : StrictMonoOn (fun t : ℝ => t - 244 - 976/t - 960/t^2) (Set.Ioi 0) := by
    intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    have h3 := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 976) ha hab
    have h4 := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 960) (sq_pos_of_pos ha)
      (pow_lt_pow_left₀ hab ha.le (by decide : (2:ℕ) ≠ 0))
    dsimp
    linarith
  have hzero : ∀ t : ℝ, 0 < t → t^3-244*t^2-976*t-960 = 0 →
      t - 244 - 976/t - 960/t^2 = 0 := by
    intro t ht he
    field_simp
    linarith
  exact hmono.injOn hu hv ((hzero u hu h1).trans (hzero v hv h2).symm)

theorem six_exact :
    ∃! U : ℝ, 0 < U ∧ U^3-244*U^2-976*U-960 = 0 ∧
      24795186270/100000000 < U ∧ U < 24795186271/100000000 ∧
      ∀ s : ℝ, 0 ≤ s → (CanFail 3 1 s ↔ 26+6*√21 < s) ∧ (CanPass 3 1 s ↔ s < U) := by
  obtain ⟨v,hv,he⟩ := (Even.edge_unique (k:=1) le_rfl).exists
  have hb := Even.six_upper_bounds hv he
  have hu := Even.load_pos 1 hv.le
  have hz := six_cubic hv he
  exact ⟨_,⟨hu,hz,hb.1,hb.2,fun _ hs => ⟨canFail_iff 1 le_rfl six_cut hs,
    Even.canPass_iff (k:=1) le_rfl hv he hs⟩⟩,fun _ h => six_cubic_unique h.1 hu h.2.1 hz⟩

end MP
