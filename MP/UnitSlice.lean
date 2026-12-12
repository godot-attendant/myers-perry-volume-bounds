module

public import MP.Triple

/-! Direct inequalities for the six-dimensional unit-mass slice. -/
@[expose] public section

noncomputable section
namespace MP
open Real Finset

/-- In the plotted range the quadratic discriminant bound follows from
nonnegativity of the product. The result holds throughout w ≥ 2. -/
theorem six_unit_slice {z w : ℝ} (hz : 0 < z) (hw : 2 ≤ w) :
    (∃ a : Bool → ℝ, SixState z 1 w a) ↔ z^3+w*z ≤ 1 ∧ 1 < 4*z^3+2*w*z := by
  have hw₀ : 0 ≤ w := by linarith
  refine (six_radius_iff hz (by norm_num : (0:ℝ) < 1) hw₀).trans ?_
  constructor
  · rintro ⟨hp,_,ht⟩
    have hh : 0 ≤ 1-z^3-w*z := nonneg_of_mul_nonneg_right hp hz
    exact ⟨by linarith,ht⟩
  · rintro ⟨hp,ht⟩
    have h₀ : 0 ≤ 1-z^3-w*z := by linarith
    have h₁ : 1-z^3-w*z ≤ 1 := by nlinarith [pow_pos hz 3]
    have h₂ : z ≤ 1 := by nlinarith [pow_pos hz 3]
    have hb : z*(1-z^3-w*z) ≤ 1 := by
      simpa using mul_le_mul h₂ h₁ h₀ (by norm_num : (0:ℝ) ≤ 1)
    exact ⟨mul_nonneg hz.le h₀,by nlinarith,ht⟩

/-- Both weak comparisons, hence also equality, are read directly from
the curve z² + w/4 = 1 in the unit-mass plane. -/
theorem six_unit_order {z w : ℝ} {a : Bool → ℝ}
    (hz : 0 < z) (h : SixState z 1 w a) :
    let x := spinVector z a
    let m := massRadius 3 z (factor x)
    let v := volumeRadius 3 z (factor x) (total x)
    (v ≤ m ↔ z^2+w/4 ≤ 1) ∧ (m ≤ v ↔ 1 ≤ z^2+w/4) := by
  have hw : 0 ≤ w := h.1 ▸ sum_nonneg (fun i _ => sq_nonneg (a i))
  have hid := six_radius_identities hz a h.1
  dsimp only at hid
  rw [h.2.1,one_mul] at hid
  dsimp only [massRadius,volumeRadius]
  rw [h.2.1,hid.2.2]
  constructor
  · rw [root_le_iff (by positivity) (by positivity) (by decide) (by decide),one_pow]
    simpa using pow_le_pow_iff_left₀ (show (0:ℝ) ≤ z^2+w/4 by positivity)
      (by norm_num : (0:ℝ) ≤ 1) (by decide : (3:ℕ) ≠ 0)
  · rw [root_le_iff (by positivity) (by positivity) (by decide) (by decide),one_pow]
    simpa using pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (show (0:ℝ) ≤ z^2+w/4 by positivity) (by decide : (3:ℕ) ≠ 0)

end MP
