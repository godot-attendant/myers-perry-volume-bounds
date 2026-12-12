module

public import MP.Angular
public import MP.Six

/-! Classification in w, the squared reduced Euclidean norm of the spins.
Every admissible state is realizable at any prescribed positive reduced mass. -/
@[expose] public section

noncomputable section
namespace MP.Angular
open Real Set Finset

theorem even_iff {n k : ℕ} (hn : 3 ≤ n) {c U : ℝ} (hc : IsCut n c)
    (hU : c < U) (hu : ∀ s : ℝ, 0 ≤ s → (CanPass n k s ↔ s < U))
    {w : ℝ} (hw : 0 ≤ w) : Pass n k w ↔ w < band n U := by
  have hp := (turn_pos hn).trans hc.beyond
  have hpos := hp.trans hU
  constructor
  · rintro ⟨s,x,hx,he,ht⟩
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    have h := (hu s hs).mp ⟨x,hx,ht⟩
    exact (he.le_band (by omega) hw hs ht).trans_lt (band_mono n hs hpos.le h)
  · intro h
    rcases le_or_gt w (band n c) with hl|hl
    · exact pass_low k hn hc hw hl
    obtain ⟨s,hs,rfl⟩ := band_inverse n hw (h.trans (band_limit n hpos.le))
    have h1 := (band_mono n).lt_iff_lt hp.le hs |>.mp hl
    have h2 := (band_mono n).lt_iff_lt hs hpos.le |>.mp h
    exact pass_middle hs ((hu _ hs).mpr h2) ((canFail_iff k hn hc hs).mpr h1)

/-- In even D = 2k+4 the upper threshold is transformed from U by s ↦ s/B(s). -/
theorem even_conserved {k : ℕ} (hk : 1 ≤ k) :
    ∃ c v : ℝ, IsCut (2*k+1) c ∧ 1 < v ∧ Even.edge k v = 0 ∧
      c < Even.loadAt k v ∧ ∀ w : ℝ, 0 ≤ w →
        (Fail (2*k+1) k w ↔ band (2*k+1) c < w) ∧
        (Pass (2*k+1) k w ↔ w < band (2*k+1) (Even.loadAt k v)) := by
  obtain ⟨c,v,hc,hv,he,hU,h⟩ := even_phase hk
  have hn : 3 ≤ 2*k+1 := by omega
  exact ⟨c,v,hc,hv,he,hU,fun _ hw => ⟨fail_iff k hn hc hw,
    even_iff hn hc hU (fun s hs => (h s hs).2) hw⟩⟩

/-- In odd D = 2k+3 there is a finite upper cutoff w < D−2,
even though the corresponding total of the xᵢ admits no such cutoff. -/
theorem odd_conserved {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, IsCut (2*k) c ∧ ∀ w : ℝ, 0 ≤ w →
      (Fail (2*k) k w ↔ band (2*k) c < w) ∧
      (Pass (2*k) k w ↔ w < ((2*k:ℕ):ℝ)+1) := by
  obtain ⟨c,hc,h⟩ := odd_phase hk
  have hn : 3 ≤ 2*k := by omega
  have hpos := (turn_pos hn).trans hc.beyond
  refine ⟨c,hc,fun w hw => ⟨fail_iff k hn hc hw,?_⟩⟩
  constructor
  · rintro ⟨s,x,hx,he,ht⟩
    have hs : 0 ≤ s := hx.2.1 ▸ total_nonneg hx.1
    exact (he.le_band (by omega) hw hs ht).trans_lt (band_limit _ hs)
  · intro hh
    rcases le_or_gt w (band (2*k) c) with hl|hl
    · exact pass_low k hn hc hw hl
    obtain ⟨s,hs,rfl⟩ := band_inverse _ hw hh
    exact pass_middle hs (h s hs).1 ((h s hs).2.mpr ((band_mono _).lt_iff_lt hpos.le hs |>.mp hl))

theorem six_conserved :
    ∃ U : ℝ, U^3-244*U^2-976*U-960 = 0 ∧
      24795186270/100000000 < U ∧ U < 24795186271/100000000 ∧
      ∀ w : ℝ, 0 ≤ w →
        (Fail 3 1 w ↔ band 3 (26+6*√21) < w) ∧ (Pass 3 1 w ↔ w < band 3 U) := by
  obtain ⟨U,_,he,hl,hh,h⟩ := six_exact.exists
  have hg : 26+6*√21 < U := by
    have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
    nlinarith [sq_nonneg (√21-5)]
  exact ⟨U,he,hl,hh,fun w hw => ⟨fail_iff _ le_rfl six_cut hw,
    even_iff le_rfl six_cut hg (fun s hs => (h s hs).2) hw⟩⟩

/-- Realization at the specified mass μ. The resulting dimensional rotation
parameters have squared Euclidean norm w times the square of the mass radius. -/
theorem realize {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {s w μ : ℝ}
    (hμ : 0 < μ) (hw : 0 ≤ w) {x : Option (Fin k) → ℝ}
    (hx : Allowed n s x) (hf : fixed n s (factor x) w) :
    ∃ (r : ℝ) (a : Option (Fin k) → ℝ), 0 < r ∧
      (∀ i, spin r (a i) = x i) ∧ Outer n x ∧ 0 < heat n x / (4*π*r) ∧
      mass n r (factor x) = μ ∧
      (∑ i, (a i)^2) = w * (root n μ)^2 ∧
      (volumeRadius n r (factor x) s ≤ root n μ ↔ TV n (factor x) s) := by
  have hp := factor_pos hx.1
  let r := root n (μ/factor x)
  have hr : 0 < r := rpow_pos_of_pos (by positivity) _
  have he : mass n r (factor x) = μ := by
    unfold mass r root
    rw [rpow_inv_natCast_pow (by positivity) hn.ne', div_mul_cancel₀ _ hp.ne']
  obtain ⟨a,ha,ho,ht,_,_,_,hv⟩ := hx.realize hn hk hr
  refine ⟨r,a,hr,ha,ho,ht,he,?_,?_⟩
  · have hs : ∑ i, (a i)^2 = r^2*s := by
      rw [← hx.2.1,total,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← ha i,spin,div_pow]
      field_simp
    have hpw : 0 ≤ w * (root n μ)^2 := mul_nonneg hw (sq_nonneg _)
    apply (pow_left_inj₀ (by positivity) hpw hn.ne').mp
    rw [hs,mul_pow,mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 2 n, pow_mul,pow_mul]
    unfold root
    rw [rpow_inv_natCast_pow hμ.le hn.ne',← show w^n * factor x^2 = s^n from hf]
    unfold mass at he
    rw [← he]
    ring
  · unfold massRadius at hv
    rwa [he] at hv

end MP.Angular
