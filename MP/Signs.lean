module

public import MP.Strict
public import MP.Conserved

/-! Complete strict/equality/violation distinctions for fixed mass and spin norm. -/
@[expose] public section

noncomputable section
namespace MP.Angular
open Real Set Finset Filter Topology

def Tight (n k : ℕ) (w : ℝ) : Prop :=
  ∃ (s : ℝ) (x : Option (Fin k) → ℝ),
    Allowed n s x ∧ fixed n s (factor x) w ∧ factor x ^ 2 = boost n s ^ n

def Strict (n k : ℕ) (w : ℝ) : Prop :=
  ∃ (s : ℝ) (x : Option (Fin k) → ℝ),
    Allowed n s x ∧ fixed n s (factor x) w ∧ boost n s ^ n < factor x ^ 2

lemma at_equality {n : ℕ} {s p w : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hf : fixed n s p w) (he : p ^ 2 = boost n s ^ n) : w = band n s := by
  have hb := boost_pos n hs
  rw [band,eq_div_iff hb.ne', ← pow_left_inj₀ (by positivity) hs hn.ne',mul_pow,← he]
  exact hf

lemma equality_position {n k : ℕ} {s c : ℝ} (hc : IsCut n c)
    {x : Option (Fin k) → ℝ} (ha : Allowed n s x) (he : factor x ^ 2 = boost n s ^ n) :
    s = 0 ∨ c ≤ s := by
  have hs : 0 ≤ s := ha.2.1 ▸ total_nonneg ha.1
  rcases hs.eq_or_lt with h|h
  · exact .inl h.symm
  right
  by_contra! hh
  have hl := one_add_total_le_factor ha.1
  rw [ha.2.1] at hl
  have hm := pow_le_pow_left₀ (by positivity) hl 2
  rw [he] at hm
  exact hh.ne ((hc.equality h).mp (le_antisymm ((hc.criterion hs).mpr hh.le) hm))

lemma pass_downward {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : CanPass n k t) : CanPass n k s := by
  rcases hd with rfl|rfl
  · exact odd_pass (by omega) hs
  · obtain ⟨_,_,_,_,_,_,he⟩ := even_phase (by omega : 1 ≤ k)
    exact (he _ hs).2.mpr (hst.trans_lt ((he _ (hs.trans hst)).2.mp h))

lemma axis_tight (k : ℕ) {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    (he : boost n s ^ n = (1+s)^2) : Tight n k (band n s) := by
  refine ⟨s,_,single_allowed k hn hs,?_,?_⟩
  · rw [fixed,split_factor,one_pow,mul_one,← he,band,div_pow,
      div_mul_cancel₀ _ (pow_pos (boost_pos _ hs) _).ne']
  · rw [split_factor,one_pow,mul_one,he]

theorem tight_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {c w : ℝ} (hc : IsCut n c) (hw : 0 ≤ w) :
    Tight n k w ↔ Pass n k w ∧ (w = 0 ∨ band n c ≤ w) := by
  have hp := (turn_pos hn).trans hc.beyond
  constructor
  · rintro ⟨s,x,hx,hf,he⟩
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    refine ⟨⟨s,x,hx,hf,he.ge⟩,?_⟩
    rw [at_equality (by omega) hs hw hf he]
    rcases equality_position hc hx he with rfl|hh
    · exact .inl (by simp [band])
    · exact .inr ((band_mono n).monotoneOn hp.le hs hh)
  · rintro ⟨⟨t,x,hx,hf,hv⟩,hw0⟩
    rcases hw0 with rfl|h
    · have hb : band n 0 = 0 := by simp [band]
      rw [← hb]
      exact axis_tight k hn le_rfl (by simp [boost])
    rcases h.eq_or_lt with h0|hl
    · rw [← h0]
      exact axis_tight k hn hp.le ((hc.equality hp).mpr rfl)
    have ht : 0 ≤ t := hx.2.1 ▸ total_nonneg hx.1
    have hb := hf.le_band (by omega) hw ht hv
    obtain ⟨s,hs,rfl⟩ := band_inverse n hw (hb.trans_lt (band_limit n ht))
    have hst := ((band_mono n).le_iff_le hs ht).mp hb
    have hsc := ((band_mono n).lt_iff_lt hp.le hs).mp hl
    obtain ⟨y,hy,he⟩ := pass_on_boundary (pass_downward hn hd hs hst ⟨x,hx,hv⟩)
      ((canFail_iff k hn hc hs).mpr hsc)
    refine ⟨s,y,hy,?_,he⟩
    rw [fixed,he,band,div_pow,div_mul_cancel₀ _ (pow_pos (boost_pos n hs) _).ne']

/-- At an equality state with nonzero spin, first raise the product at fixed s.
Then slightly increase s and concentrate to reach exactly the original w. -/
lemma strict_from_tight {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {s : ℝ} (hs : 0 < s) {x : Option (Fin k) → ℝ}
    (hx : Allowed n s x) (he : factor x ^ 2 = boost n s ^ n) :
    Strict n k (band n s) := by
  obtain ⟨c,hc⟩ := exists_cut hn
  have hsc := (equality_position hc hx he).resolve_left hs.ne'
  obtain ⟨y,hy,hp⟩ := strict_total (by omega : k < n) (by omega) hs ⟨x,hx,he.ge⟩
  let z := fun (t : ℝ) (i : Option (Fin k)) => t*y i
  have he1 : z 1 = y := by ext i; simp [z]
  have hzn : ∀ i, 0 ≤ z 1 i := by rw [he1]; exact hy.1
  have htemp : ContinuousAt (fun t => heat n (z t)) 1 :=
    heat_continuous (u:=z) n (fun i => by unfold z; fun_prop) hzn
  have ht : ∀ᶠ t in 𝓝 (1:ℝ), 0 < heat n (z t) :=
    htemp.eventually (lt_mem_nhds (by simpa only [he1] using hy.2.2))
  have hprod : Continuous (fun t => factor (z t)^2) := by
    unfold factor z
    refine Continuous.pow (continuous_finsetProd _ ?_) 2
    intro i _
    fun_prop
  have hlim : Continuous (fun t : ℝ => (t*boost n s)^n) := by fun_prop
  have hv : ∀ᶠ t in 𝓝 (1:ℝ), (t*boost n s)^n < factor (z t)^2 :=
    hlim.continuousAt.tendsto.eventually_lt hprod.continuousAt.tendsto
      (by simpa only [he1,one_mul] using hp)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,hheat,hg⟩ := (hnear.and ((ht.and hv).filter_mono nhdsWithin_le_nhds)).exists
  have ht0 := zero_lt_one.trans ht1
  have hA : Allowed n (t*s) (z t) := by
    refine ⟨fun i => mul_nonneg ht0.le (hy.1 i),?_,hheat⟩
    simp only [total,z,← mul_sum]
    rw [show ∑ i, y i = s from hy.2.1]
  have hb : boost n (t*s) < t*boost n s := by
    unfold boost
    rw [mul_add,mul_one,← mul_div_assoc]
    linarith
  have hts := mul_pos ht0 hs
  have hb' := pow_lt_pow_left₀ hb (boost_pos n hts.le).le (by omega : n ≠ 0)
  have hc' : c < t*s := hsc.trans_lt (by nlinarith)
  have hl : (1+t*s)^2 < boost n (t*s)^n :=
    lt_of_not_ge (mt (hc.criterion hts.le).mp hc'.not_ge)
  obtain ⟨v,ha,hev⟩ := hA.between (hl.trans hb').le hg.le
  refine ⟨t*s,v,ha,?_,hb'.trans_eq hev.symm⟩
  rw [fixed,hev,← mul_pow,band]
  have hh := boost_pos n hs.le
  congr 1
  field_simp

theorem strict_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {w : ℝ} (hw : 0 ≤ w) : Strict n k w ↔ Pass n k w ∧ 0 < w := by
  constructor
  · rintro ⟨s,x,hx,hf,ht⟩
    refine ⟨⟨s,x,hx,hf,ht.le⟩,hw.lt_of_ne ?_⟩
    intro hw0
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    have hs0 : s = 0 := by
      rw [fixed,← hw0,zero_pow (by omega : n ≠ 0),zero_mul] at hf
      exact (pow_eq_zero_iff (by omega : n ≠ 0)).mp hf.symm
    have h := reverse_isoperimetric (n:=n) (by simp; omega : Fintype.card (Option (Fin k)) ≤ n+1) hx.1
    rw [RI,hx.2.1,hs0] at h
    rw [hs0] at ht
    simp only [boost,zero_div,add_zero,one_pow] at ht h
    exact ht.not_ge (by simpa using (pow_le_pow_left₀ (factor_pos hx.1).le h 2))
  · rintro ⟨⟨s,x,hx,hf,ht⟩,hw'⟩
    rcases (show boost n s ^ n ≤ factor x ^ 2 from ht).lt_or_eq with h|he
    · exact ⟨s,x,hx,hf,h⟩
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    have hw0 := at_equality (by omega) hs hw hf he.symm
    have hsp : 0 < s := hs.lt_of_ne (by intro h0; rw [← h0,band,zero_div] at hw0; exact hw'.ne' hw0)
    rw [hw0]
    exact strict_from_tight hn hd hsp hx he.symm

end MP.Angular
