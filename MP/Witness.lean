module

public import MP.Basic

/-! The horizon, temperature and a rational counterexample to the first step of (48). -/
@[expose] public section

noncomputable section
namespace MP
open Real

/-- Squared dimensionless rotation. -/
def spin (r a : ℝ) : ℝ := (a/r)^2
/-- Singly rotating Myers–Perry horizon polynomial, with zero radial factors removed.
Only used when n = D-3 ≥ 3. The horizon equation is radial n a y = μ. -/
def radial (n : ℕ) (a y : ℝ) : ℝ := y^n + a^2 * y^(n-2)
def temperature (n : ℕ) (r x : ℝ) : ℝ :=
  ((n:ℝ) - 2*x / (1+x)) / (4 * π * r)

/-- No choice of a positive inner root or a negative-temperature branch is possible here. -/
theorem single_physical {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    0 < mass n r (1+spin r a) ∧
    (∀ y : ℝ, 0 < y → (radial n a y = mass n r (1+spin r a) ↔ y = r)) ∧
    0 < temperature n r (spin r a) := by
  have hx : 0 ≤ spin r a := sq_nonneg _
  have he : mass n r (1+spin r a) = radial n a r := by
    unfold mass spin radial
    rw [mul_add, mul_one, div_pow, ← mul_div_assoc, add_right_inj,
      div_eq_iff (by positivity : r^2 ≠ 0), mul_assoc (a^2), ← pow_add,
      Nat.sub_add_cancel (by omega : 2 ≤ n), mul_comm]
  have hmono : StrictMonoOn (radial n a) (Set.Ioi 0) := by
    intro x hx' y _ hxy
    have h : 0 ≤ x := le_of_lt hx'
    exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hxy h (by omega : n ≠ 0))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hxy.le _) (sq_nonneg a))
  refine ⟨by unfold mass; positivity, ?_, ?_⟩
  · intro y hy
    rw [he]
    exact ⟨fun h => hmono.injOn hy hr h, fun h => congrArg (radial n a) h⟩
  · have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h : 2 * spin r a / (1 + spin r a) < 2 :=
      (div_lt_iff₀ (by linarith : 0 < 1 + spin r a)).mpr (by linarith)
    exact div_pos (by linarith) (by positivity)

/-- An explicit, non-extremal D=6 solution, r₊=1, a=8.
The area, mass and volume *radii* obey A < M < V in this example. -/
theorem six_dimensional_counterexample :
    (∀ y : ℝ, 0 < y → (y^3 + 64*y = 65 ↔ y = 1)) ∧
    spin 1 8 = 64 ∧
    temperature 3 1 (spin 1 8) = 67/(260*π) ∧ 0 < temperature 3 1 (spin 1 8) ∧
    mass 3 1 (1+spin 1 8) = 65 ∧ volume 3 1 (1+spin 1 8) (spin 1 8) = 1105 ∧
    area 3 1 (1+spin 1 8) = 65 ∧
    areaRadius 3 1 (1+spin 1 8) < massRadius 3 1 (1+spin 1 8) ∧
    massRadius 3 1 (1+spin 1 8) < volumeRadius 3 1 (1+spin 1 8) (spin 1 8) := by
  have hp := single_physical (n:=3) le_rfl (r:=1) zero_lt_one 8
  have h : spin 1 8 = 64 := by norm_num [spin]
  refine ⟨?_, h, ?_, hp.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy' := hp.2.1 y hy
    norm_num [mass, radial, spin] at hy'
    exact hy'
  · rw [h]
    unfold temperature
    push_cast
    field_simp
    ring
  · norm_num [mass, h]
  · norm_num [volume, h, boost]
  · norm_num [area, h]
  · rw [h, ← not_le]
    unfold massRadius areaRadius mass area
    rw [root_le_iff (by positivity) (by positivity) (by decide) (by decide)]
    norm_num
  · rw [h, ← not_le, volume_le_mass_iff (by decide) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [TV, boost]

/-- The original dimensional inequality with an arbitrary positive unit-sphere area.
Mass, area and volume here use G=1. -/
theorem counterexample_in_physical_units (ω : ℝ) (hω : 0 < ω) :
    let M := 4 * ω / (16*π) * 65
    let V := ω / 5 * 1105
    let A := ω * 65
    0 < M ∧ 0 < V ∧ 0 < A ∧
    (A / ω) ^ ((4:ℝ)⁻¹) < (16*π*M/(4*ω)) ^ ((3:ℝ)⁻¹) ∧
    (16*π*M/(4*ω)) ^ ((3:ℝ)⁻¹) < (5*V/ω) ^ ((5:ℝ)⁻¹) := by
  intro M V A
  have hm : 16*π*M/(4*ω) = 65 := by unfold M; field_simp
  have hv : 5*V/ω = 1105 := by unfold V; field_simp
  have ha : A/ω = 65 := by unfold A; field_simp
  rw [hm, hv, ha]
  have hh := six_dimensional_counterexample.2.2.2.2.2.2.2
  refine ⟨by unfold M; positivity, by unfold V; positivity, by unfold A; positivity, ?_⟩
  norm_num [massRadius, areaRadius, volumeRadius, mass, area, volume, spin, boost, root] at hh ⊢
  exact hh

end MP
