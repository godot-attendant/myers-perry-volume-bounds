module

public import MP.Threshold
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Dependence on dimension and the sharp dimension-independent test. -/
@[expose] public section

noncomputable section
namespace MP
open Real Filter Topology

lemma log_lower {a : ℝ} (ha : 0 < a) : (a-1)/a ≤ log a := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at h
  rw [sub_div, div_self ha.ne', one_div]
  linarith

/-- With a fixed spin, adding a dimension strictly worsens the logarithmic margin. -/
theorem profile_dim_decrease (n : ℕ) {x : ℝ} (hx : 0 < x) :
    profile (n+1) x < profile n x := by
  have ha := boost_pos n hx.le
  have hb := boost_pos (n+1) hx.le
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have hl := log_lower hb
  have hh : (n:ℝ)*(boost n x / boost (n+1) x - 1) <
      (boost (n+1) x - 1)/boost (n+1) x := by
    unfold boost
    push_cast
    field_simp
    linarith
  have ht := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_lt (hh.trans_le hl)
  unfold profile
  push_cast
  linarith

theorem cut_dim_decrease {n : ℕ} {c d : ℝ} (hn : 3 ≤ n)
    (h : IsCut n c) (h' : IsCut (n+1) d) : d < c := by
  have hp := (turn_pos hn).trans h.beyond
  have hv := profile_dim_decrease n hp
  rw [h.zero] at hv
  exact lt_of_not_ge fun he => hv.not_ge ((profile_iff hp.le).mp ((h'.criterion hp.le).mpr he))

theorem boosted_limit (x : ℝ) :
    Tendsto (fun n : ℕ => boost n x ^ n) atTop (𝓝 (exp x)) := by
  have ht : Tendsto (fun n : ℕ => (↑n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n => boost n x) atTop (𝓝 1) := by
    simpa [boost] using
      (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=x)).div_atTop ht)
  have hh : Tendsto (fun n : ℕ => boost n x ^ (n+1)) atTop (𝓝 (exp x)) := by
    simpa [boost, Function.comp_def] using
      (tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)
  have he := hh.div hb one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [hb.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with n hn
  change boost n x ^ (n+1) / boost n x = _
  rw [pow_succ]
  exact mul_div_cancel_right₀ _ hn

theorem all_dimensions_iff {x : ℝ} (hx : 0 ≤ x) :
    (∀ n : ℕ, 3 ≤ n → TV n (1+x) x) ↔ exp x ≤ (1+x)^2 := by
  constructor
  · intro h
    exact le_of_tendsto (boosted_limit x) ((eventually_ge_atTop 3).mono (fun n hn => h n hn))
  · intro h n _
    have hl : 1 ≤ boost n x := le_add_of_nonneg_right (by positivity)
    have hu := one_add_div_pow_le_exp (m:=n+1) (x:=x) (by
      have h0 : 0 ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
      linarith)
    push_cast at hu
    exact (pow_le_pow_right₀ hl (Nat.le_succ n)).trans (hu.trans h)

def asymptoticMargin (x : ℝ) : ℝ := 2 * log (1+x) - x

lemma asymptotic_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt asymptoticMargin ((1-x)/(1+x)) x := by
  have h := ((((hasDerivAt_id' x).const_add 1).log
    (by dsimp; linarith)).const_mul (2:ℝ)).sub (hasDerivAt_id' x)
  convert h using 1
  · rfl
  field_simp
  ring

lemma asymptotic_iff {x : ℝ} (hx : 0 ≤ x) :
    exp x ≤ (1+x)^2 ↔ 0 ≤ asymptoticMargin x := by
  rw [← log_le_log_iff (exp_pos _) (pow_pos (by positivity : 0 < 1+x) _),
      log_exp, log_pow]
  unfold asymptoticMargin
  push_cast
  exact sub_nonneg.symm

/-- A single positive limiting spin. The inequality holds in all dimensions up to it. -/
theorem limiting_cut :
    ∃ c : ℝ, 1 < c ∧ exp c = (1+c)^2 ∧
      (∀ x : ℝ, 0 ≤ x → ((∀ n : ℕ, 3 ≤ n → TV n (1+x) x) ↔ x ≤ c)) ∧
      (∀ a : ℕ → ℝ, (∀ n, 3 ≤ n → IsCut n (a n)) → Tendsto a atTop (𝓝 c)) := by
  have hf : ContinuousOn asymptoticMargin (Set.Ici 0) :=
    fun _ hx => (asymptotic_deriv hx).continuousAt.continuousWithinAt
  have hup : StrictMonoOn asymptoticMargin (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.mono Set.Icc_subset_Ici_self) ?_
    rw [interior_Icc]
    intro x hx
    rw [(asymptotic_deriv hx.1.le).deriv]
    exact div_pos (sub_pos.mpr hx.2) (by linarith [hx.1])
  have hdown : StrictAntiOn asymptoticMargin (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (hf.mono
      (Set.Ici_subset_Ici.mpr zero_le_one)) ?_
    rw [interior_Ici]
    intro x hx
    change 1 < x at hx
    rw [(asymptotic_deriv (by linarith : 0 ≤ x)).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h0 : asymptoticMargin 0 = 0 := by simp [asymptoticMargin]
  have h1 : 0 < asymptoticMargin 1 := by
    rw [← h0]
    exact hup (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have h2 : asymptoticMargin 64 < 0 := by
    rw [← not_le, ← asymptotic_iff (by norm_num), ← all_dimensions_iff (by norm_num)]
    exact fun hall => (by norm_num [TV,boost] : ¬TV 3 (1+64) 64) (hall 3 le_rfl)
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 64)
    (hf.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr zero_le_one)))
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h2.le,h1.le⟩)
  have hpos := hc.1.lt_of_ne (by intro he; rw [← he] at hz; linarith)
  have hcrit : ∀ x : ℝ, 0 ≤ x → ((∀ n : ℕ, 3 ≤ n → TV n (1+x) x) ↔ x ≤ c) := by
    intro x hx
    rw [all_dimensions_iff hx, asymptotic_iff hx]
    rcases le_total x 1 with hl|hr
    · exact iff_of_true (h0.ge.trans (hup.monotoneOn ⟨le_rfl,zero_le_one⟩ ⟨hx,hl⟩ hx))
        (hl.trans hc.1)
    · rw [← hz]
      exact hdown.le_iff_ge hc.1 hr
  have he : exp c = (1+c)^2 := by
    apply log_injOn_pos (exp_pos _) (pow_pos (by linarith : 0 < 1+c) _)
    rw [log_exp, log_pow]
    unfold asymptoticMargin at hz
    push_cast
    linarith
  refine ⟨c,hpos,he,hcrit,?_⟩
  intro a ha
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hcp : 0 ≤ c := by linarith
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact hb.trans_le (((ha n hn).criterion hcp).mp ((hcrit c hcp).mpr le_rfl n hn))
  · intro b hb
    have hbp : 0 ≤ b := by linarith
    have hlt : (1+b)^2 < exp b := by
      rw [← not_le, ← all_dimensions_iff hbp, hcrit b hbp]
      exact hb.not_ge
    filter_upwards [eventually_ge_atTop 3, (boosted_limit b).eventually_const_lt hlt] with n hn hbn
    exact lt_of_not_ge fun hab => hbn.not_ge (((ha n hn).criterion hbp).mpr hab)

end MP
