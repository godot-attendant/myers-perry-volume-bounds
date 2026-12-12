module

public import MP.Volume
public import MP.Phase
public import MP.Dimension
public import MP.Entropy
public import MP.Reentry

/-!
# Main physical example with all normalizations connected

Bool indexes the two rotation planes of D=6. Only the first spin is nonzero.
The area of the unit four-sphere may be left as any ω>0 because it cancels.
-/
@[expose] public section

noncomputable section
namespace MP
open Real Filter Topology Adiabatic

def spins6 (i : Bool) : ℝ := if i then 8 else 0

lemma spins6_values :
    factor (squares spins6) = 65 ∧ total (squares spins6) = 64 ∧
      heat 3 (squares spins6) = 67/65 := by
  norm_num [spins6, squares, factor, total, heat, Fintype.prod_bool, Fintype.sum_bool]

/-- The mass, area, temperature, horizon and pressure response are for the same solution. -/
theorem physical_counterexample (ω : ℝ) (hω : 0 < ω) :
    let M := physicalMass 3 ω 1 spins6 0
    let V := ω / 5 * 1105
    let A := ω * area 3 1 (factor (squares spins6))
    let T := heat 3 (squares spins6)/(4*π*1)
    M = 4*ω/(16*π)*65 ∧ A = ω*65 ∧ T = 67/(260*π) ∧
    0 < T ∧ 0 < M ∧ 0 < V ∧ 0 < A ∧
    Outer 3 (squares spins6) ∧
    (∀ ρ : ℝ, 0 < ρ → (ρ^3 + 64*ρ = 65 ↔ ρ = 1)) ∧
    (∀ᶠ t in 𝓝 (0:ℝ),
      0 < rPath 3 1 spins6 t ∧
      (∀ i, 0 < 1-t*(y (spins6 i) t)^2 ∧ charge (y (spins6 i) t) t = spins6 i) ∧
      ω * adsArea 3 (rPath 3 1 spins6 t) (fun i => y (spins6 i) t) t = A) ∧
    Tendsto (fun t => (physicalMass 3 ω 1 spins6 t - M) /
      (pressure 3 1 spins6 t - pressure 3 1 spins6 0)) (𝓝[≠] (0:ℝ)) (𝓝 V) ∧
    (A / ω) ^ ((4:ℝ)⁻¹) < (16*π*M/(4*ω)) ^ ((3:ℝ)⁻¹) ∧
    (16*π*M/(4*ω)) ^ ((3:ℝ)⁻¹) < (5*V/ω) ^ ((5:ℝ)⁻¹) := by
  intro M V A T
  obtain ⟨hp,hs,ht⟩ := spins6_values
  have hm : M = 4*ω/(16*π)*65 := by
    unfold M physicalMass
    rw [mass_path_initial _ zero_lt_one,hp]
    norm_num [mass]
  have ha : A = ω*65 := by unfold A; rw [hp]; norm_num [area]
  have htp : 0 < heat 3 (squares spins6) := by rw [ht]; norm_num
  have hraw := counterexample_in_physical_units ω hω
  refine ⟨hm,ha,?_,div_pos htp (by positivity),hm.symm ▸ hraw.1,hraw.2.1,ha.symm ▸ hraw.2.2.1,
    outer_of_heat (squares_nonneg _) htp,six_dimensional_counterexample.1,?_,?_,?_⟩
  · unfold T
    rw [ht]
    field_simp
    norm_num
  · filter_upwards [fixed_charges 3 zero_lt_one spins6] with t h
    exact ⟨h.1,h.2.1,congrArg (ω * ·) h.2.2⟩
  · have hv := thermodynamic_volume 3 ω zero_lt_one spins6
    rw [hp,hs,show volume 3 1 65 64 = 1105 by norm_num [volume,boost],
      show (↑(3:ℕ):ℝ)+2 = 5 by norm_num] at hv
    exact hv
  · rw [hm,ha]
    exact hraw.2.2.2

end MP
