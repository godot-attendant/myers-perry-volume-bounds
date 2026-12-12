module

public import MP.Limit

/-!
# Is the angular term alone the infimum of the thermodynamic volume?

The angular term 4 π ΣJᵢ²/((D-1)M) is always a strict lower bound.
It is sharp exactly in the odd-dimensional large-norm regime.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset Physical Filter Topology

lemma atRadius_zero (n : ℕ) {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq : ℝ) :
    atRadius n ω M Jsq 0 = 4*π*Jsq/(((n:ℝ)+2)*M) := by
  unfold atRadius normSq reducedMass
  field_simp
  ring

lemma atRadius_strict (n : ℕ) {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    atRadius n ω M Jsq a < atRadius n ω M Jsq b := by
  apply (radiusSq_mono n hω hM Jsq).lt_iff_lt.mp
  rw [radius_atRadius n hω hM,radius_atRadius n hω hM]
  exact pow_lt_pow_left₀ hab ha (by decide : (2:ℕ) ≠ 0)

theorem angular_floor_lt {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {ω M Jsq V : ℝ} (hω : 0 < ω) (hM : 0 < M) (hV : AtVolume n k ω M Jsq V) :
    4*π*Jsq/(((n:ℝ)+2)*M) < V := by
  obtain ⟨r,hr,he⟩ := (atVolume_iff_fits hn hk hω hM Jsq V).mp hV
  rw [← atRadius_zero n hω hM Jsq]
  apply (radiusSq_mono n hω hM Jsq).lt_iff_lt.mp
  rw [he,radius_atRadius n hω hM,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_pos_of_pos hr.1

lemma glb_iff_near {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq : ℝ) :
    IsGLB {V | AtVolume n k ω M Jsq V} (4*π*Jsq/(((n:ℝ)+2)*M)) ↔
      NearZero n k (reducedMass n ω M) (normSq n M Jsq) := by
  have h := atVolume_iff_fits hn hk hω hM Jsq
  have hm := radiusSq_mono n hω hM Jsq
  constructor
  · intro hL ε hε
    by_contra! hn'
    have hl : atRadius n ω M Jsq ε ∈ lowerBounds {V | AtVolume n k ω M Jsq V} := by
      intro V hV
      obtain ⟨r,hr,he⟩ := (h V).mp hV
      apply hm.le_iff_le.mp
      rw [he,radius_atRadius n hω hM]
      exact pow_le_pow_left₀ hε.le (hn' r hr) 2
    have hu := hL.2 hl
    rw [← atRadius_zero n hω hM Jsq] at hu
    exact (atRadius_strict n hω hM Jsq le_rfl hε).not_ge hu
  · intro ha
    refine ⟨fun V hV => (angular_floor_lt hn hk hω hM hV).le,?_⟩
    intro v hv
    by_contra! hlt
    rw [← atRadius_zero n hω hM Jsq] at hlt
    have hc : ContinuousAt (atRadius n ω M Jsq) 0 := by unfold atRadius; fun_prop
    have he : ∀ᶠ r in 𝓝 (0:ℝ), atRadius n ω M Jsq r < v := hc.eventually (gt_mem_nhds hlt)
    obtain ⟨r,hr,hh⟩ := near_event ha he
    exact hh.not_ge (hv ((h _).mpr ⟨r,hr,radius_atRadius n hω hM Jsq r⟩))

lemma norm_threshold {k : ℕ} (hk : 2 ≤ k) {ω M Jsq : ℝ}
    (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) :
    reducedMass (2*k) ω M ≤ (normSq (2*k) M Jsq/(k:ℝ))^k ↔
      (k:ℝ) ≤ index (2*k) ω M Jsq := by
  let μ := reducedMass (2*k) ω M
  let Q := normSq (2*k) M Jsq
  have hμ : 0 < μ := by unfold μ reducedMass; positivity
  have hQ : 0 ≤ Q := by unfold Q normSq; positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hd : 0 < root (2*k) μ := rpow_pos_of_pos hμ _
  have he : ((root (2*k) μ)^2)^k = μ := by
    rw [← pow_mul,root,rpow_inv_natCast_pow hμ.le (by omega : 2*k ≠ 0)]
  change μ ≤ (Q/(k:ℝ))^k ↔ (k:ℝ) ≤ Q/(root (2*k) μ)^2
  rw [le_div_iff₀ (by positivity),mul_comm,← le_div_iff₀ hk',
    ← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (root (2*k) μ)^2)
      (by positivity : 0 ≤ Q/(k:ℝ)) (by omega : k ≠ 0),he]

theorem angular_floor_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) :
    IsGLB {V | AtVolume n k ω M Jsq V} (4*π*Jsq/(((n:ℝ)+2)*M)) ↔
      n = 2*k ∧ (k:ℝ) ≤ index n ω M Jsq := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  have hQ : 0 ≤ normSq n M Jsq := by unfold normSq; positivity
  rw [glb_iff_near (n:=n) (k:=k) (by omega) (by omega) hω hM,near_zero_iff hn hd hμ hQ]
  refine and_congr_right fun he => ?_
  subst n
  exact norm_threshold (by omega) hω hM hJ

end MP.Spectrum
