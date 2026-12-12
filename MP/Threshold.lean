module

public import MP.Basic

/-! A sharp spin threshold in every dimension, with no numerical root oracle. -/
@[expose] public section

noncomputable section
namespace MP
open Real Set

/-- Logarithm of the single-spin ratio after raising the length scales to n(n+2). -/
def profile (n : ℕ) (x : ℝ) : ℝ :=
  2*log (1+x) - (n:ℝ)*log (boost n x)

def turn (n : ℕ) : ℝ := ((n:ℝ)+2)/((n:ℝ)-2)

lemma turn_pos {n : ℕ} (hn : 3 ≤ n) : 0 < turn n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold turn
  exact div_pos (by linarith) (by linarith)

lemma profile_iff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    TV n (1+x) x ↔ 0 ≤ profile n x := by
  unfold TV profile
  rw [← log_le_log_iff (pow_pos (boost_pos n hx) _) (pow_pos (by linarith : 0 < 1+x) _),
    log_pow, log_pow]
  push_cast
  exact sub_nonneg.symm

lemma profile_zero_iff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    profile n x = 0 ↔ boost n x ^ n = (1+x)^2 := by
  have hp := pow_pos (boost_pos n hx) n
  have hq := pow_pos (by linarith : 0 < 1+x) 2
  unfold profile
  have he : log (boost n x ^ n) = log ((1+x)^2) ↔ boost n x ^ n = (1+x)^2 :=
    log_injOn_pos.eq_iff hp hq
  rw [← he, log_pow, log_pow]
  push_cast
  constructor <;> intro h <;> linarith

@[simp] lemma profile_origin (n : ℕ) : profile n 0 = 0 := by
  simp [profile, boost]

lemma slope_profile {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (profile n)
      (((n:ℝ)+2-((n:ℝ)-2)*x)/((1+x)*((n:ℝ)+1+x))) x := by
  have hu := (hasDerivAt_id' x).const_add (1:ℝ)
  have hv := ((hasDerivAt_id' x).div_const ((n:ℝ)+1)).const_add (1:ℝ)
  have h := ((hu.log (by dsimp; linarith)).const_mul (2:ℝ)).sub
    ((hv.log (boost_pos n hx).ne').const_mul (n:ℝ))
  convert h using 1
  · rfl
  have h1 : (1:ℝ)+x ≠ 0 := by positivity
  have h2 : (n:ℝ)+1+x ≠ 0 := by positivity
  have hb := (boost_pos n hx).ne'
  unfold boost at hb
  field_simp
  ring

lemma cont_profile (n : ℕ) : ContinuousOn (profile n) (Ici 0) := by
  intro x hx
  exact (slope_profile (n:=n) hx).continuousAt.continuousWithinAt

lemma profile_up {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (profile n) (Icc 0 (turn n)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((cont_profile n).mono Icc_subset_Ici_self) ?_
  rw [interior_Icc]
  intro x hx
  have hx0 := hx.1
  rw [(slope_profile (n:=n) hx0.le).deriv]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs := (lt_div_iff₀ (show 0 < (n:ℝ)-2 by linarith)).mp hx.2
  exact div_pos (by linarith) (by positivity)

lemma profile_down {n : ℕ} (hn : 3 ≤ n) :
    StrictAntiOn (profile n) (Ici (turn n)) := by
  have h0 := turn_pos hn
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ((cont_profile n).mono (Ici_subset_Ici.mpr h0.le)) ?_
  rw [interior_Ici]
  intro x hx
  change turn n < x at hx
  have hx0 := h0.trans hx
  rw [(slope_profile (n:=n) hx0.le).deriv]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs := (div_lt_iff₀ (show 0 < (n:ℝ)-2 by linarith)).mp hx
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- A deliberately coarse finite endpoint suffices for the existence argument. -/
lemma profile_negative_far {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : ((n:ℝ)+1)^n ≤ x) : profile n x < 0 := by
  have h : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [← not_le, ← profile_iff h.le]
  unfold TV
  apply not_le_of_gt
  have hmx : ((n:ℝ)+1)^n < (1+x)^(n-2) := calc
    _ < 1+x := by linarith
    _ ≤ (1+x)^(n-2) := le_self_pow₀ (by linarith) (by omega)
  have hbase : (1+x) / ((n:ℝ)+1) ≤ boost n x := by
    unfold boost
    field_simp
    linarith
  calc
    (1+x)^2 < ((1+x)/((n:ℝ)+1))^n := by
      rw [div_pow, lt_div_iff₀ (by positivity)]
      calc
        _ < (1+x)^2 * (1+x)^(n-2) := mul_lt_mul_of_pos_left hmx (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ n)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

/-- No reversal occurs in the two low dimensions, even without a horizon restriction. -/
theorem low_dim {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 2) {x : ℝ} (hx : 0 ≤ x) :
    TV n (1+x) x := by
  rcases (by omega : n=1 ∨ n=2) with rfl|rfl <;> norm_num [TV, boost] <;> nlinarith

/-- A full sign chart, phrased so later arguments do not rely on choosing a root. -/
structure IsCut (n : ℕ) (c : ℝ) : Prop where
  beyond : turn n < c
  zero : profile n c = 0
  below : ∀ x : ℝ, 0 < x → x < c → 0 < profile n x
  above : ∀ x : ℝ, c < x → profile n x < 0

theorem exists_cut {n : ℕ} (hn : 3 ≤ n) : ∃ c, IsCut n c := by
  have ht := turn_pos hn
  have hmax : 0 < profile n (turn n) := by
    simpa using (profile_up hn (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht)
  let y : ℝ := ((n:ℝ)+1)^n + turn n
  have hty : turn n < y := by unfold y; exact lt_add_of_pos_left _ (by positivity)
  have hy : profile n y < 0 := profile_negative_far hn (le_add_of_nonneg_right ht.le)
  obtain ⟨c,hc,hc0⟩ := intermediate_value_Icc' hty.le
    ((cont_profile n).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.le)))
    (show (0:ℝ) ∈ Icc (profile n y) (profile n (turn n)) from ⟨hy.le,hmax.le⟩)
  have htc := hc.1.lt_of_ne (by intro he; rw [← he] at hc0; linarith)
  refine ⟨c, htc, hc0, ?_, ?_⟩
  · intro x hx hxc
    rcases le_total x (turn n) with le|ge
    · simpa using (profile_up hn (left_mem_Icc.mpr ht.le) ⟨hx.le,le⟩ hx)
    · rw [← hc0]
      exact profile_down hn ge htc.le hxc
  · intro x hx
    rw [← hc0]
    exact profile_down hn htc.le (htc.trans hx).le hx

theorem IsCut.criterion {n : ℕ} {c x : ℝ} (h : IsCut n c) (hx : 0 ≤ x) :
    TV n (1+x) x ↔ x ≤ c := by
  rw [profile_iff hx]
  constructor
  · intro he
    exact le_of_not_gt fun hlt => (h.above x hlt).not_ge he
  · intro he
    rcases hx.eq_or_lt with rfl|hp
    · simp
    rcases he.eq_or_lt with rfl|hl
    · exact h.zero.ge
    exact (h.below _ hp hl).le

theorem IsCut.equality {n : ℕ} {c x : ℝ} (h : IsCut n c) (hx : 0 < x) :
    boost n x ^ n = (1+x)^2 ↔ x = c := by
  rw [← profile_zero_iff hx.le]
  exact ⟨fun he => le_antisymm (le_of_not_gt fun hlt => (h.above _ hlt).ne he)
    (le_of_not_gt fun hlt => (h.below _ hx hlt).ne' he), fun he => he ▸ h.zero⟩

theorem unique_positive_cut {n : ℕ} (hn : 3 ≤ n) :
    ∃! c : ℝ, 0 < c ∧ boost n c ^ n = (1+c)^2 := by
  obtain ⟨c,hc⟩ := exists_cut hn
  have hpos := (turn_pos hn).trans hc.beyond
  exact ⟨c, ⟨hpos,(hc.equality hpos).mpr rfl⟩, fun _ hz => (hc.equality hz.1).mp hz.2⟩

end MP
