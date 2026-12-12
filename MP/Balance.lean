module

public import MP.Endpoints

/-!
# Explicit criterion for attainment of the lower volume endpoint

Along the equal-magnitude branch, the zero-temperature endpoint is excluded.
The final test involves only the mass, squared spin norm and dimension.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Set Physical

/-- Total squared horizon-scaled spin at zero temperature on the balanced branch. -/
def balanceTotal (n k : ℕ) : ℝ :=
  ((k:ℝ)+1)^2 / offset n k - ((k:ℝ)+1)

lemma excess_lt_iff {n k : ℕ} (hd : n = 2*k ∨ n = 2*k+1) (s : ℝ) :
    excess n k s < 0 ↔ s < balanceTotal n k := by
  rw [balanceTotal, lt_sub_iff_add_lt, lt_div_iff₀ (offset_bounds hd).1, excess, sub_neg]
  ring_nf

lemma balanceTotal_pos {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1) :
    0 < balanceTotal n k := by
  have hk : 1 ≤ k := by omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [← excess_lt_iff hd]
  unfold excess
  nlinarith [mul_le_mul_of_nonneg_right (offset_bounds hd).2
    (show 0 ≤ (k:ℝ)+1 by positivity)]

/-- The log of the n-th power of the reduced norm on the balanced branch. -/
def balanceLog (n k : ℕ) (s : ℝ) : ℝ :=
  (n:ℝ)*log s - 2*((k:ℝ)+1)*log (boost k s)

lemma balanceLog_deriv (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (balanceLog n k) (-2 * excess n k x / (x * ((k:ℝ)+1+x))) x := by
  have h := ((hasDerivAt_id' x).div_const ((k:ℝ)+1)).const_add (1:ℝ)
  have g := ((hasDerivAt_log hx.ne').const_mul (n:ℝ)).sub
    ((h.log (boost_pos k hx.le).ne').const_mul (2*((k:ℝ)+1)))
  convert g using 1
  · rfl
  have hb := (boost_pos k hx.le).ne'
  unfold boost at hb
  field_simp
  unfold excess offset
  ring

lemma balance_bound {n k : ℕ} (hd : n = 2*k ∨ n = 2*k+1) {s : ℝ}
    (hs : 0 < s) (ht : s < balanceTotal n k) :
    s^n * boost k (balanceTotal n k)^(2*(k+1)) <
      (balanceTotal n k)^n * boost k s^(2*(k+1)) := by
  have hp := hs.trans ht
  have hmono : StrictMonoOn (balanceLog n k) (Icc s (balanceTotal n k)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (balanceLog_deriv n k (hs.trans_le hx.1)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    have hx' := hs.trans hx.1
    rw [(balanceLog_deriv n k hx').deriv]
    exact div_pos (mul_pos_of_neg_of_neg (by norm_num) ((excess_lt_iff hd x).mpr hx.2))
      (by positivity)
  have H := hmono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hb := boost_pos k hs.le
  have hB := boost_pos k hp.le
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  push_cast
  unfold balanceLog at H
  linarith

lemma balance_mass_iff {n k : ℕ} {μ Q r s : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hs : 0 < s) (he : Q/r^2 = s) :
    μ/r^n = boost k s^(k+1) ↔ Q^n/μ^2 = s^n/boost k s^(2*(k+1)) := by
  have hb := boost_pos k hs.le
  have hQ : Q^n = s^n * (r^n)^2 := by
    rw [(div_eq_iff (by positivity : r^2 ≠ 0)).mp he,mul_pow,← pow_mul,← pow_mul,
      Nat.mul_comm n 2]
  rw [← pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0),
    div_pow,div_eq_iff (by positivity),div_eq_div_iff (by positivity) (by positivity),
    hQ, ← pow_mul,Nat.mul_comm (k+1) 2]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ (pow_pos hs n).ne'
    rw [← h]
    ring

/-- Exact open cutoff for the existence of a smallest admissible radius. -/
theorem exists_least_radius_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    (∃ r : ℝ, IsLeast {R | Fits n k μ Q R} r) ↔
    Q^n * boost k (balanceTotal n k)^(2*(k+1)) < (balanceTotal n k)^n * μ^2 := by
  have h0 := balanceTotal_pos hn hd
  have hb := boost_pos k h0.le
  have hnn : n ≠ 0 := by omega
  rcases hQ.eq_or_lt with h|h
  · subst Q
    rw [zero_pow hnn, zero_mul]
    refine iff_of_true ?_ (by positivity)
    let r := root n μ
    have hr : 0 < r := rpow_pos_of_pos hμ _
    have he : r^n = μ := rpow_inv_natCast_pow hμ.le hnn
    refine ⟨r,(least_radius_iff hn hd le_rfl).mpr ⟨hr,?_,?_⟩⟩
    · rwa [zero_div, excess_lt_iff hd]
    · simp [he,boost,hμ.ne']
  rw [← div_lt_div_iff₀ (pow_pos hμ 2) (pow_pos hb _)]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨hpos,hlt,hp⟩ := (least_radius_iff hn hd hQ).mp hr
    have hs : 0 < Q/r^2 := by positivity
    rw [(balance_mass_iff hμ hpos hs rfl).mp hp,
      div_lt_div_iff₀ (pow_pos (boost_pos k hs.le) _) (pow_pos hb _)]
    exact balance_bound hd hs ((excess_lt_iff hd _).mp hlt)
  · intro hlt
    let f := fun s : ℝ => s^n/boost k s^(2*(k+1))
    have hc : ContinuousOn f (Icc 0 (balanceTotal n k)) := by
      unfold f
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · unfold boost
        fun_prop
      · intro x hx
        exact (pow_pos (boost_pos k hx.1) _).ne'
    have hz : f 0 = 0 := by simp [f,hnn]
    have hp : 0 < Q^n / μ^2 := by positivity
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc h0.le hc
      (show Q^n/μ^2 ∈ Icc (f 0) (f (balanceTotal n k)) from ⟨hz.le.trans hp.le,hlt.le⟩)
    have hs' := hs.1.lt_of_ne (by intro he'; rw [← he',hz] at he; exact hp.ne he)
    have hl := hs.2.lt_of_ne (by
      intro he'
      change Q^n/μ^2 < f (balanceTotal n k) at hlt
      rw [he'] at he
      exact hlt.ne' he)
    let r := √(Q/s)
    have hr : 0 < r := by unfold r; positivity
    have he' : Q/r^2 = s := by
      rw [show r^2 = Q/s from sq_sqrt (by positivity : 0 ≤ Q/s)]
      field_simp
    refine ⟨r,(least_radius_iff hn hd hQ).mpr ⟨hr,?_,?_⟩⟩
    · rwa [he',excess_lt_iff hd]
    · rw [he']
      exact (balance_mass_iff hμ hr hs' he').mpr he.symm

/-- The minimum thermodynamic volume exists precisely below the same cutoff.
At fixed M, the dimensional squared spin norm is Q = (m/(2M))² ∑ Jᵢ². -/
theorem exists_least_volume_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) :
    (∃ V : ℝ, IsLeast {W | AtVolume n k ω M Jsq W} V) ↔
    normSq n M Jsq ^ n * boost k (balanceTotal n k)^(2*(k+1)) <
      (balanceTotal n k)^n * reducedMass n ω M ^ 2 := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  have hQ : 0 ≤ normSq n M Jsq := by unfold normSq; positivity
  rw [← exists_least_radius_iff hn hd hμ hQ]
  constructor
  · rintro ⟨V,hV⟩
    obtain ⟨r,hr,he,hp,_⟩ := (least_volume_iff hn hd hω hM hJ V).mp hV
    exact ⟨r,(least_radius_iff hn hd hQ).mpr ⟨hr,he,hp⟩⟩
  · rintro ⟨r,hR⟩
    obtain ⟨hr,he,hp⟩ := (least_radius_iff hn hd hQ).mp hR
    exact ⟨atRadius n ω M Jsq r,(least_volume_iff hn hd hω hM hJ _).mpr ⟨r,hr,he,hp,rfl⟩⟩

end MP.Spectrum
