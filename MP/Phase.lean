module

public import MP.Boundary

/-!
# Complete fixed-total feasibility diagram

CanFail asks whether at least one physical split violates the inequality.
CanPass asks whether at least one physical split satisfies it. The predicates
can hold simultaneously. Equality at an extremal point is excluded by T>0.
-/
@[expose] public section

noncomputable section
namespace MP
open Real
namespace Even

theorem even_small_pass {k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hl : s < loadAt k 1) :
    CanPass (2*k+1) k s := by
  let z : ℝ := 1 + s / ((k:ℝ)+1)
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hp : 0 < z := zero_lt_one.trans_le hz
  have ht : z < 2*((k:ℝ)+1) := by
    rw [load_one] at hl
    unfold z
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨splitSpin k z z,⟨split_nonneg _ hz hz,?_,?_⟩,?_⟩
  · rw [split_total]
    unfold z
    field_simp
    ring
  · rw [split_heat _ _ hz hz]
    push_cast
    field_simp
    linarith
  · have hb : boost (2*k+1) s ≤ z := by
      unfold z boost
      push_cast
      exact add_le_add_right (div_le_div_of_nonneg_left hs (by positivity) (by linarith)) _
    unfold TV
    rw [split_factor, mul_comm z, ← pow_succ, ← pow_mul]
    exact (pow_le_pow_left₀ (boost_pos _ hs).le hb _).trans
      (pow_le_pow_right₀ hz (by omega : 2*k+1 ≤ (k+1)*2))

theorem canPass_iff {k : ℕ} (hk : 1 ≤ k) {v s : ℝ} (hv : 1 < v) (he : edge k v = 0)
    (hs : 0 ≤ s) : CanPass (2*k+1) k s ↔ s < loadAt k v := by
  rcases lt_or_ge s (loadAt k 1) with hl|hl
  · exact iff_of_true (even_small_pass hs hl)
      (hl.trans (load_mono hk Set.self_mem_Ici hv.le hv))
  obtain ⟨u,hu,rfl⟩ := represent hk hl
  rw [pass_at_edge hk hu, ← he, (edge_anti hk).lt_iff_gt hv.le hu,
    (load_mono hk).lt_iff_lt hu hv.le]

lemma cap_strict {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 1 ≤ v) :
    1+loadAt k v < cap k v := by
  have ha := small_gt k (zero_lt_one.trans_le hv)
  have hb := ha.trans_le (small_le k hv)
  have hk' : 0 < (k:ℝ) := by positivity
  have h := one_add_mul_sub_le_pow (by linarith : -1 ≤ big k v) k
  unfold loadAt cap
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ small k v))
  linarith [mul_pos (mul_pos hk' (sub_pos.mpr hb)) (sub_pos.mpr ha)]

lemma distinct_cuts {k : ℕ} (hk : 1 ≤ k) {v c : ℝ} (hv : 1 < v) (he : edge k v = 0)
    (hc : IsCut (2*k+1) c) : c < loadAt k v := by
  have hs := load_pos k hv.le
  have hh := cap_strict hk hv.le
  have hcp : 0 < cap k v := by linarith
  have hn := pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [edge_eq_log k (zero_lt_one.trans hv)] at he
  have he' := sub_eq_zero.mp he
  have hp := log_lt_log (by positivity) hn
  rw [he',log_lt_log_iff (by positivity) (pow_pos (boost_pos _ hs.le) _)] at hp
  exact lt_of_not_ge fun h => hp.not_ge ((hc.criterion hs.le).mpr h)

theorem six_upper_bounds {v : ℝ} (hv : 1 < v) (he : edge 1 v = 0) :
    24795186270 / 100000000 < loadAt 1 v ∧ loadAt 1 v < 24795186271 / 100000000 := by
  let p : ℝ := 122967799142 / 1000000000
  let q : ℝ := 122967799143 / 1000000000
  have hp : 1 ≤ p := by norm_num [p]
  have hq : 1 ≤ q := by norm_num [q]
  have h1 : 0 < edge 1 p := by
    rw [edge_eq_log 1 (zero_lt_one.trans_le hp),sub_pos,
      log_lt_log_iff (pow_pos (boost_pos _ (load_pos _ hp).le) _)
        (by norm_num [cap,small,big,p])]
    norm_num [cap,boost,loadAt,small,big,p]
  have h2 : edge 1 q < 0 := by
    rw [edge_eq_log 1 (zero_lt_one.trans_le hq),sub_neg,
      log_lt_log_iff (by norm_num [cap,small,big,q])
        (pow_pos (boost_pos _ (load_pos _ hq).le) _)]
    norm_num [cap,boost,loadAt,small,big,q]
  have h3 : p < v := ((edge_anti (k:=1) le_rfl).lt_iff_gt hv.le hp).mp (by linarith)
  have h4 : v < q := ((edge_anti (k:=1) le_rfl).lt_iff_gt hq hv.le).mp (by linarith)
  exact ⟨lt_trans (by norm_num [loadAt,small,big,p]) (load_mono le_rfl hp hv.le h3),
    lt_trans (load_mono le_rfl hv.le hq h4) (by norm_num [loadAt,small,big,q])⟩

end Even

/-- Combined classification. Odd D = 2k+3, k ≥ 2. -/
theorem odd_phase {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, IsCut (2*k) c ∧ ∀ s : ℝ, 0 ≤ s →
      CanPass (2*k) k s ∧ (CanFail (2*k) k s ↔ c < s) := by
  have hn : 3 ≤ 2*k := by omega
  obtain ⟨c,hc⟩ := exists_cut hn
  exact ⟨c,hc,fun _ hs => ⟨odd_pass (by omega) hs,canFail_iff k hn hc hs⟩⟩

/-- Combined classification. Even D = 2k+4, k ≥ 1. -/
theorem even_phase {k : ℕ} (hk : 1 ≤ k) :
    ∃ c v : ℝ, IsCut (2*k+1) c ∧ 1 < v ∧ Even.edge k v = 0 ∧
      c < Even.loadAt k v ∧ ∀ s : ℝ, 0 ≤ s →
        (CanFail (2*k+1) k s ↔ c < s) ∧
        (CanPass (2*k+1) k s ↔ s < Even.loadAt k v) := by
  have hn : 3 ≤ 2*k+1 := by omega
  obtain ⟨c,hc⟩ := exists_cut hn
  obtain ⟨v,hv,he⟩ := (Even.edge_unique hk).exists
  exact ⟨c,v,hc,hv,he,Even.distinct_cuts hk hv he hc,
    fun _ hs => ⟨canFail_iff k hn hc hs,Even.canPass_iff hk hv he hs⟩⟩

theorem six_phase :
    ∃ U : ℝ, 24795186270/100000000 < U ∧ U < 24795186271/100000000 ∧
      ∀ s : ℝ, 0 ≤ s → (CanFail 3 1 s ↔ 26+6*√21 < s) ∧ (CanPass 3 1 s ↔ s < U) := by
  obtain ⟨v,hv,he⟩ := (Even.edge_unique (k:=1) le_rfl).exists
  have hh := Even.six_upper_bounds hv he
  exact ⟨_,hh.1,hh.2,fun _ hs => ⟨canFail_iff 1 le_rfl six_cut hs,
    Even.canPass_iff (k:=1) le_rfl hv he hs⟩⟩

end MP
