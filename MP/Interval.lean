module

public import MP.Inverse

/-!
# No gaps in the positive-temperature volume image

A change in radius first dilutes the squared spins. Concentrating the new
list can then restore the prescribed mass, as long as the one-axis mass
does not exceed it. No connectedness assumption on the spin domain is used.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset Physical

def axisMass (n : ℕ) (Q r : ℝ) := r^n + Q*r^(n-2)

lemma axisMass_mono {n : ℕ} (hn : 3 ≤ n) {Q : ℝ} (hQ : 0 ≤ Q) :
    StrictMonoOn (axisMass n Q) (Set.Ici 0) := by
  intro a ha b _ hab
  exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hab ha (by omega : n ≠ 0))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le (n-2)) hQ)

lemma axisMass_formula {n : ℕ} (hn : 3 ≤ n) (Q : ℝ) {r : ℝ} (hr : 0 < r) :
    axisMass n Q r = (1+Q/r^2)*r^n := by
  have h : r^(n-2)*r^2 = r^n := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n)]
  unfold axisMass
  field_simp
  linarith [congrArg (fun z : ℝ => Q*z) h]

lemma fits_lower {n k : ℕ} (hn : 3 ≤ n) {μ Q r : ℝ} (h : Fits n k μ Q r) :
    axisMass n Q r ≤ μ := by
  obtain ⟨hr,x,hx,hp⟩ := h
  rw [axisMass_formula hn Q hr,← le_div_iff₀ (by positivity),← hp,← hx.2.1]
  exact one_add_total_le_factor hx.1

lemma dilute {n k : ℕ} {μ Q r R : ℝ} (h : Fits n k μ Q r) (hlt : r < R) :
    ∃ y : Option (Fin k) → ℝ, Allowed n (Q/R^2) y ∧ μ/R^n < factor y := by
  obtain ⟨hr,x,hx,hp⟩ := h
  have hR := hr.trans hlt
  let b := R/r
  have hb : 1 < b := (one_lt_div hr).mpr hlt
  have hb' := zero_lt_one.trans hb
  let y := fun i => x i/b^2
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx.1 i) (sq_nonneg _)
  have hle : ∀ i, y i ≤ x i := fun i => div_le_self (hx.1 i) (one_le_pow₀ hb.le)
  have hs : total y = Q/R^2 := by
    have he : total y = total x/b^2 := by unfold total y; rw [sum_div]
    rw [he,hx.2.1]
    unfold b
    field_simp
  refine ⟨y,⟨hy,hs,hx.2.2.trans_le (heat_antitone n hy hle)⟩,?_⟩
  have hu := hx.outer.2 b hb
  change factor x < b^n * factor y at hu
  rw [hp,show b = R/r from rfl,div_pow] at hu
  field_simp at hu ⊢
  linarith

/-- A radius larger than a feasible one is also feasible precisely up to the
one-axis root. This handles zero norm without dividing by the total. -/
theorem fits_upward {n k : ℕ} (hn : 3 ≤ n) {μ Q r R : ℝ} (hQ : 0 ≤ Q)
    (h : Fits n k μ Q r) (hle : r ≤ R) : Fits n k μ Q R ↔ axisMass n Q R ≤ μ := by
  refine ⟨fits_lower hn,?_⟩
  intro hl
  rcases hle.eq_or_lt with rfl|hlt
  · exact h
  have hR := h.1.trans hlt
  rw [axisMass_formula hn Q hR,← le_div_iff₀ (by positivity)] at hl
  obtain ⟨y,hy,hp⟩ := dilute h hlt
  exact ⟨hR,interpolate (by positivity) hy hl hp.le⟩

theorem radius_interval {n k : ℕ} (hn : 3 ≤ n) {μ Q r R t : ℝ} (hQ : 0 ≤ Q)
    (h : Fits n k μ Q r) (H : Fits n k μ Q R) (hl : r ≤ t) (hu : t ≤ R) :
    Fits n k μ Q t := by
  have ht := h.1.trans_le hl
  exact (fits_upward hn hQ h hl).mpr
    (((axisMass_mono hn hQ).monotoneOn ht.le H.1.le hu).trans (fits_lower hn H))

theorem greatest_radius {n : ℕ} (k : ℕ) (hn : 3 ≤ n) {μ Q : ℝ}
    (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    ∃ R : ℝ, 0 < R ∧ axisMass n Q R = μ ∧
      Allowed n (Q/R^2) (splitSpin k (1+Q/R^2) 1) ∧
      factor (splitSpin k (1+Q/R^2) 1) = μ/R^n ∧
      IsGreatest {r | Fits n k μ Q r} R := by
  let u := 1+μ
  have hu : 1 ≤ u := by unfold u; linarith
  have hu' := zero_lt_one.trans_le hu
  have h0 : axisMass n Q 0 = 0 := by
    simp [axisMass,zero_pow (by omega : n ≠ 0),zero_pow (by omega : n-2 ≠ 0)]
  have hm : μ ≤ axisMass n Q u := by
    have h1 : μ ≤ u^n := by
      exact le_trans (by unfold u; linarith : μ ≤ u)
        (by simpa using pow_le_pow_right₀ hu (show 1 ≤ n by omega))
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  have hc : Continuous (axisMass n Q) := by unfold axisMass; fun_prop
  obtain ⟨R,hR,he⟩ := intermediate_value_Icc hu'.le hc.continuousOn
    (show μ ∈ Set.Icc (axisMass n Q 0) (axisMass n Q u) from ⟨h0.le.trans hμ.le,hm⟩)
  have hr : 0 < R := hR.1.lt_of_ne (by intro h; rw [← h,h0] at he; linarith)
  have ha := single_allowed k hn (show 0 ≤ Q/R^2 by positivity)
  have hp : factor (splitSpin k (1+Q/R^2) 1) = μ/R^n := by
    rw [split_factor,one_pow,mul_one,eq_div_iff (by positivity),← axisMass_formula hn Q hr]
    exact he
  refine ⟨R,hr,he,ha,hp,⟨hr,_,ha,hp⟩,?_⟩
  intro r h
  have hh : Fits n k μ Q r := h
  exact le_of_not_gt fun hlt =>
    ((axisMass_mono hn hQ) hr.le hh.1.le hlt).not_ge ((fits_lower hn hh).trans he.ge)

lemma radiusSq_mono (n : ℕ) {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M)
    (Jsq : ℝ) : StrictMono (radiusSq n ω M Jsq) := by
  intro a b hab
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  unfold radiusSq
  have hh := div_lt_div_of_pos_right
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab
      (by positivity : 0 < (n:ℝ)+2)) hω) hμ
  linarith

/-- At fixed physical mass and squared spin norm, every intermediate
thermodynamic volume is attained. -/
theorem volume_interval {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq)
    {U V W : ℝ} (hU : AtVolume n k ω M Jsq U) (hW : AtVolume n k ω M Jsq W)
    (hl : U ≤ V) (hu : V ≤ W) : AtVolume n k ω M Jsq V := by
  have h := inverse_radius (n:=n) (k:=k) (by omega) (by omega) hω hM Jsq
  have hm := (radiusSq_mono n hω hM Jsq).monotone
  exact (h V).mpr (radius_interval hn (by unfold normSq; positivity)
    ((h U).mp hU) ((h W).mp hW) (sqrt_le_sqrt (hm hl)) (sqrt_le_sqrt (hm hu)))

end MP.Spectrum
