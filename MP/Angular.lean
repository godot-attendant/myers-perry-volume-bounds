module

public import MP.Redistribute

/-!
# The two thresholds in conserved quantities

Let μ = 16πM/((D-2)ω) and w = (∑ aᵢ²) / μ^(2/n). At fixed mass this fixes
the Euclidean norm of the angular momenta, since aᵢ=(D-2)Jᵢ/(2M).
The nonnegative w is encoded without radicals, by w^n P²=s^n.
-/
@[expose] public section

noncomputable section
namespace MP.Angular
open Real Set

def band (n : ℕ) (s : ℝ) := s / boost n s
def fixed (n : ℕ) (s p w : ℝ) : Prop := w^n * p^2 = s^n

def Pass (n k : ℕ) (w : ℝ) : Prop :=
  ∃ (s : ℝ) (x : Option (Fin k) → ℝ),
    Allowed n s x ∧ fixed n s (factor x) w ∧ TV n (factor x) s

def Fail (n k : ℕ) (w : ℝ) : Prop :=
  ∃ (s : ℝ) (x : Option (Fin k) → ℝ),
    Allowed n s x ∧ fixed n s (factor x) w ∧ ¬ TV n (factor x) s

lemma band_mono (n : ℕ) : StrictMonoOn (band n) (Ici 0) := by
  intro a ha b hb hab
  unfold band
  rw [div_lt_div_iff₀ (boost_pos n ha) (boost_pos n hb)]
  unfold boost
  field_simp
  linarith [mul_lt_mul_of_pos_right hab (by positivity : 0 < (n:ℝ)+1)]

lemma band_limit (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : band n s < (n:ℝ)+1 := by
  rw [band, div_lt_iff₀ (boost_pos n hs), boost]
  field_simp
  linarith

lemma band_inverse (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (hu : w < (n:ℝ)+1) :
    ∃ s : ℝ, 0 ≤ s ∧ band n s = w := by
  have hh := sub_pos.mpr hu
  let s := w*((n:ℝ)+1)/((n:ℝ)+1-w)
  have hs : 0 ≤ s := by unfold s; positivity
  refine ⟨s,hs,?_⟩
  rw [band, div_eq_iff (boost_pos n hs).ne']
  unfold boost s
  field_simp
  ring

lemma fixed.le_band {n : ℕ} {w p s : ℝ} (hf : fixed n s p w)
    (hn : 0 < n) (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : TV n p s) :
    w ≤ band n s := by
  have hb := boost_pos n hs
  rw [band, le_div_iff₀ hb]
  have h : (w*boost n s)^n ≤ s^n := by
    rw [mul_pow, ← show w^n * p^2 = s^n from hf]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg hw n)
  exact le_of_not_gt fun hh => h.not_gt (pow_lt_pow_left₀ hh hs hn.ne')

lemma fixed.gt_band {n : ℕ} {w p s : ℝ} (hf : fixed n s p w)
    (hw : 0 ≤ w) (hs : 0 < s) (ht : ¬ TV n p s) : band n s < w := by
  have hb := boost_pos n hs.le
  rw [band, div_lt_iff₀ hb]
  have hw' : 0 < w^n := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p)
    rw [show w^n * p^2 = s^n from hf] at hh
    exact (pow_pos hs n).not_ge hh
  have h : s^n < (w*boost n s)^n := by
    rw [mul_pow, ← show w^n * p^2 = s^n from hf]
    exact mul_lt_mul_of_pos_left (lt_of_not_ge ht) hw'
  exact lt_of_not_ge fun hh => h.not_ge (pow_le_pow_left₀ (by positivity) hh _)

lemma axis_above {n : ℕ} (hn : 3 ≤ n) {c w : ℝ} (hc : IsCut n c)
    (hw : 0 ≤ w) (hu : band n c < w) :
    ∃ s : ℝ, c < s ∧ fixed n s (1+s) w := by
  have hp := (turn_pos hn).trans hc.beyond
  let f := fun s : ℝ => s^n - w^n*(1+s)^2
  have hc0 : f c < 0 := by
    have h := (div_lt_iff₀ (boost_pos n hp.le)).mp hu
    have hh := pow_lt_pow_left₀ h hp.le (by omega : n ≠ 0)
    rw [mul_pow, (hc.equality hp).mpr rfl] at hh
    exact sub_neg.mpr hh
  let b := 1+c+4*w^n
  have hnn := pow_nonneg hw n
  have hcb : c ≤ b := by unfold b; linarith
  have hb : 1 ≤ b := by unfold b; linarith
  have hfb : 0 ≤ f b := by
    apply sub_nonneg.mpr
    calc
      w^n * (1+b)^2 ≤ w^n * (2*b)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hnn
      _ = (4*w^n)*b^2 := by ring
      _ ≤ b*b^2 := mul_le_mul_of_nonneg_right (by unfold b; linarith) (sq_nonneg b)
      _ = b^3 := by ring
      _ ≤ b^n := pow_le_pow_right₀ hb hn
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hcb hf.continuousOn
    (show (0:ℝ) ∈ Icc (f c) (f b) from ⟨hc0.le,hfb⟩)
  exact ⟨s,hs.1.lt_of_ne (by intro h; rw [← h] at he; linarith),(sub_eq_zero.mp he).symm⟩

lemma axis_below {n : ℕ} (hn : 3 ≤ n) {c w : ℝ} (hc : IsCut n c)
    (hw : 0 ≤ w) (hu : w ≤ band n c) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ c ∧ fixed n s (1+s) w := by
  have hp := (turn_pos hn).trans hc.beyond
  let f := fun s : ℝ => s^n - w^n*(1+s)^2
  have hc0 : 0 ≤ f c := by
    have hb := boost_pos n hp.le
    have h := (le_div_iff₀ hb).mp hu
    have hh := pow_le_pow_left₀ (by positivity) h n
    rw [mul_pow, (hc.equality hp).mpr rfl] at hh
    exact sub_nonneg.mpr hh
  have h0 : f 0 ≤ 0 := by
    rw [show f 0 = 0^n - w^n*(1+0)^2 from rfl, zero_pow (by omega : n ≠ 0)]
    exact sub_nonpos.mpr (by positivity)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hp.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f c) from ⟨h0,hc0⟩)
  exact ⟨s,hs.1,hs.2,(sub_eq_zero.mp he).symm⟩

theorem fail_iff {n : ℕ} (k : ℕ) (hn : 3 ≤ n) {c w : ℝ} (hc : IsCut n c)
    (hw : 0 ≤ w) : Fail n k w ↔ band n c < w := by
  have hp := (turn_pos hn).trans hc.beyond
  constructor
  · rintro ⟨s,x,hx,he,hv⟩
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    have hg := (canFail_iff k hn hc hs).mp ⟨x,hx,hv⟩
    exact (band_mono n hp.le hs hg).trans (he.gt_band hw (hp.trans hg) hv)
  · intro h
    obtain ⟨s,hs,he⟩ := axis_above hn hc hw h
    have hl := (hp.trans hs).le
    refine ⟨s,_,single_allowed k hn hl,?_,?_⟩
    · rwa [split_factor,one_pow,mul_one]
    · rw [split_factor,one_pow,mul_one,hc.criterion hl]
      exact hs.not_ge

theorem pass_low {n : ℕ} (k : ℕ) (hn : 3 ≤ n) {c w : ℝ} (hc : IsCut n c)
    (hw : 0 ≤ w) (hu : w ≤ band n c) : Pass n k w := by
  obtain ⟨s,hs,hl,he⟩ := axis_below hn hc hw hu
  refine ⟨s,_,single_allowed k hn hs,?_,?_⟩
  · rwa [split_factor,one_pow,mul_one]
  · rwa [split_factor,one_pow,mul_one,hc.criterion hs]

theorem pass_middle {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hp : CanPass n k s)
    (hf : CanFail n k s) : Pass n k (band n s) := by
  obtain ⟨x,hx,he⟩ := pass_on_boundary hp hf
  refine ⟨s,x,hx,?_,he.ge⟩
  rw [fixed,band,div_pow,he,div_mul_cancel₀ _ (pow_pos (boost_pos n hs) _).ne']

end MP.Angular
