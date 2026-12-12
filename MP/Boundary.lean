module

public import MP.Distribution

/-!
# The even-dimensional extremal boundary

Use the ratio v ≥ 1 of large to small values of 1+x. On T=0 the
values are a=2(k+v)/v and b=2(k+v). The total is increasing and
the best logarithmic margin is decreasing in v.
-/
@[expose] public section

noncomputable section
namespace MP.Even
open Real

def big (k : ℕ) (v : ℝ) := 2*((k:ℝ)+v)
def small (k : ℕ) (v : ℝ) := big k v / v
def loadAt (k : ℕ) (v : ℝ) := small k v + k*big k v - ((k:ℝ)+1)
def cap (k : ℕ) (v : ℝ) := small k v * big k v ^ k
def den (k : ℕ) (v : ℝ) := 2*k*v^2+(2*(k:ℝ)^2+k+3)*v+2*k

lemma big_pos (k : ℕ) {v : ℝ} (hv : 0 < v) : 0 < big k v := by
  unfold big
  positivity

lemma den_pos (k : ℕ) {v : ℝ} (hv : 0 < v) : 0 < den k v := by
  unfold den
  positivity

lemma small_gt (k : ℕ) {v : ℝ} (hv : 0 < v) : 1 < small k v := by
  rw [small,lt_div_iff₀ hv]
  unfold big
  linarith [Nat.cast_nonneg (α:=ℝ) k]

lemma small_le (k : ℕ) {v : ℝ} (hv : 1 ≤ v) : small k v ≤ big k v :=
  div_le_self (big_pos k (zero_lt_one.trans_le hv)).le hv

lemma edge_eq (k : ℕ) {v : ℝ} (hv : 0 < v) : (small k v)⁻¹+k/big k v = 1/2 := by
  unfold small big
  field_simp
  ring

lemma load_pos (k : ℕ) {v : ℝ} (hv : 1 ≤ v) : 0 < loadAt k v := by
  have h1 := small_gt k (zero_lt_one.trans_le hv)
  have h2 := small_le k hv
  unfold loadAt
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

lemma load_one (k : ℕ) : loadAt k 1 = ((k:ℝ)+1)*(2*k+1) := by
  unfold loadAt small big
  ring

lemma load_cont (k : ℕ) : ContinuousOn (loadAt k) (Set.Ici 1) := by
  intro v hv
  have hp : 0 < v := zero_lt_one.trans_le hv
  apply ContinuousAt.continuousWithinAt
  unfold loadAt small big
  fun_prop (disch:=positivity)

theorem load_mono {k : ℕ} (hk : 1 ≤ k) : StrictMonoOn (loadAt k) (Set.Ici 1) := by
  intro v hv w _ hvw
  change 1 ≤ v at hv
  have hv' : 0 < v := by linarith
  have hw' : 0 < w := by linarith
  have hwv : 1 < v*w := by nlinarith
  have he : loadAt k w - loadAt k v = 2*k*(w-v)*(v*w-1)/(v*w) := by
    unfold loadAt small big
    field_simp
    ring
  rw [← sub_pos,he]
  have hk' : 0 < (k:ℝ) := by positivity
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hvw)) (sub_pos.mpr hwv))
    (by positivity)

theorem represent {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : loadAt k 1 ≤ s) :
    ∃ v : ℝ, 1 ≤ v ∧ loadAt k v = s := by
  have hsp := (load_pos k (v:=1) le_rfl).trans_le hs
  let w := s+k+1
  have hw : 1 ≤ w := by unfold w; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hkw : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hwb : s ≤ loadAt k w := by
    have ha := small_gt k (zero_lt_one.trans_le hw)
    have hb : 2*w ≤ big k w := by unfold big; linarith
    have h1 : 0 < w := by linarith
    unfold loadAt
    have h2 : w = s+k+1 := rfl
    nlinarith
  obtain ⟨v,hv,hvs⟩ := intermediate_value_Icc hw
    ((load_cont k).mono Set.Icc_subset_Ici_self) (show s ∈ Set.Icc _ _ from ⟨hs,hwb⟩)
  exact ⟨v,hv.1,hvs⟩

lemma boost_formula (k : ℕ) {v : ℝ} (hv : 0 < v) :
    boost (2*k+1) (loadAt k v) = den k v / ((2*k+2)*v) := by
  unfold boost loadAt small big den
  push_cast
  field_simp
  ring

/-- Twice the logarithm of the supremal product minus n times the log of the boost. -/
def edge (k : ℕ) (v : ℝ) :=
  2*(((k:ℝ)+1)*log (big k v) - log v) -
    (2*(k:ℝ)+1)*(log (den k v) - log (2*(k:ℝ)+2) - log v)

lemma edge_eq_log (k : ℕ) {v : ℝ} (hv : 0 < v) :
    edge k v = log (cap k v ^ 2) - log (boost (2*k+1) (loadAt k v) ^ (2*k+1)) := by
  have hb := big_pos k hv
  have hd := den_pos k hv
  rw [boost_formula k hv]
  unfold edge cap small
  rw [log_pow, log_pow, log_mul (div_pos hb hv).ne' (pow_pos hb _).ne',
    log_pow,log_div hb.ne' hv.ne',log_div hd.ne' (by positivity),log_mul (by positivity) hv.ne']
  push_cast
  ring

lemma pass_at_edge {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 1 ≤ v) :
    CanPass (2*k+1) k (loadAt k v) ↔ 0 < edge k v := by
  have hv' := zero_lt_one.trans_le hv
  have ha := small_gt k hv'
  have hb := big_pos k hv'
  have hp : 0 < cap k v := mul_pos (zero_lt_one.trans ha) (pow_pos hb _)
  rw [even_pass_iff (s:=loadAt k v) hk ha (small_le k hv) (edge_eq k hv') rfl,
    edge_eq_log k hv', sub_pos, log_lt_log_iff
      (pow_pos (boost_pos _ (load_pos k hv).le) _) (pow_pos hp 2)]
  rfl

lemma den_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (den k) (4*k*v + (2*(k:ℝ)^2+k+3)) v := by
  have h := hasDerivAt_id' v
  have hd := ((((h.pow 2).const_mul (2*k:ℝ)).add
    (h.const_mul (2*(k:ℝ)^2+k+3))).add_const (2*(k:ℝ)))
  convert hd using 1
  · rfl
  norm_num
  ring

def slope (k : ℕ) (v : ℝ) :=
  -(2*(k:ℝ)*(v-1)*(v^2+2*((k:ℝ)-1)*v+(k:ℝ)*(2*k-1))) /
    (v*((k:ℝ)+v)*den k v)

lemma edge_deriv (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (edge k) (slope k v) v := by
  have h := hasDerivAt_id' v
  have hb := ((h.const_add (k:ℝ)).const_mul 2).log (big_pos k hv).ne'
  have hd := (den_deriv k v).log (den_pos k hv).ne'
  have hl := hasDerivAt_log hv.ne'
  have he := ((((hb.const_mul ((k:ℝ)+1)).sub hl).const_mul 2).sub
    (((hd.sub_const (log (2*(k:ℝ)+2))).sub hl).const_mul (2*(k:ℝ)+1)))
  convert he using 1
  · rfl
  have hdp := den_pos k hv
  unfold slope
  field_simp
  unfold den
  ring

theorem edge_cont (k : ℕ) : ContinuousOn (edge k) (Set.Ici 1) :=
  fun _ hv => (edge_deriv k (zero_lt_one.trans_le hv)).continuousAt.continuousWithinAt

theorem edge_anti {k : ℕ} (hk : 1 ≤ k) : StrictAntiOn (edge k) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (edge_cont k) ?_
  rw [interior_Ici]
  intro v hv
  change 1 < v at hv
  have hv' := zero_lt_one.trans hv
  have hd := den_pos k hv'
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have h0 := sub_nonneg.mpr hk'
  have h1 := sub_pos.mpr hv
  have h2 : 0 < 2*(k:ℝ)-1 := by linarith
  rw [(edge_deriv k hv').deriv]
  unfold slope
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

lemma edge_one_pos (k : ℕ) : 0 < edge k 1 := by
  have hm : 1 < 2*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h : boost (2*k+1) (loadAt k 1) < 2*((k:ℝ)+1) := by
    rw [load_one]
    unfold boost
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hcap : cap k 1 = (2*((k:ℝ)+1))^(k+1) := by
    unfold cap small big
    rw [div_one, pow_succ, mul_comm]
  have h0 := boost_pos (2*k+1) (load_pos k (v:=1) le_rfl).le
  rw [edge_eq_log k zero_lt_one,sub_pos,hcap,
    log_lt_log_iff (by positivity) (by positivity),← pow_mul]
  exact (pow_lt_pow_left₀ h h0.le (by omega : 2*k+1 ≠ 0)).trans
    (pow_right_strictMono₀ hm (by omega : 2*k+1 < (k+1)*2))

lemma edge_negative_far {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 1 ≤ v)
    (hV : (2*(k:ℝ)+2)^(2*k+1+2) < v) : edge k v < 0 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hv' := zero_lt_one.trans_le hv
  let m : ℝ := 2*k+2
  let b := big k v
  have hm : 0 < m := by unfold m; positivity
  have hb : 0 < b := big_pos k hv'
  have hvb : v < b := by unfold b big; linarith
  have ha := small_gt k hv'
  have hsmall : small k v ≤ m := by
    unfold small big m
    rw [div_le_iff₀ hv']
    nlinarith
  have hbnd : b / m ≤ boost (2*k+1) (loadAt k v) := by
    unfold boost loadAt
    push_cast
    rw [show 2*(k:ℝ)+1+1 = m by unfold m; ring]
    change b/m ≤ 1+(small k v+k*b-((k:ℝ)+1))/m
    field_simp
    unfold m
    nlinarith
  have hcap : 0 < cap k v := mul_pos (zero_lt_one.trans ha) (pow_pos hb _)
  have hcap' : cap k v ≤ m*b^k := mul_le_mul_of_nonneg_right hsmall (by positivity)
  rw [edge_eq_log k hv',sub_neg, log_lt_log_iff (by positivity)
    (pow_pos (boost_pos _ (load_pos k hv).le) _)]
  calc
    _ ≤ (m*b^k)^2 := pow_le_pow_left₀ hcap.le hcap' _
    _ < (b/m)^(2*k+1) := by
      rw [div_pow, lt_div_iff₀ (by positivity),mul_pow, ← pow_mul]
      calc
        _ = b^(2*k) * m^(2*k+1+2) := by rw [pow_add m (2*k+1) 2,mul_comm k 2]; ring
        _ < b^(2*k) * b := mul_lt_mul_of_pos_left (hV.trans hvb) (by positivity)
        _ = _ := by rw [pow_succ]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbnd _

theorem edge_unique {k : ℕ} (hk : 1 ≤ k) :
    ∃! v : ℝ, 1 < v ∧ edge k v = 0 := by
  let w : ℝ := (2*(k:ℝ)+2)^(2*k+1+2)+1
  have hw : 1 < w := by unfold w; exact lt_add_of_pos_left _ (by positivity)
  have hn := edge_negative_far hk hw.le (by unfold w; linarith)
  have hp := edge_one_pos k
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hw.le
    ((edge_cont k).mono Set.Icc_subset_Ici_self) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,hp.le⟩)
  have hh := hv.1.lt_of_ne (by intro h; rw [← h] at he; linarith)
  exact ⟨v,⟨hh,he⟩,fun y h => (edge_anti hk).injOn h.1.le hv.1 (h.2.trans he.symm)⟩

end MP.Even
