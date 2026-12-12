module

public import MP.Interval

/-!
# Closed and open endpoints

A minimum is attained exactly at a positive-temperature equal split.
The argument takes a smaller nearby radius whenever the product has slack.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset Physical Filter Topology

lemma smaller_of_slack {n k : ℕ} (hn : 3 ≤ n) {μ Q r : ℝ} (hQ : 0 ≤ Q)
    (h : Fits n k μ Q r) {y : Option (Fin k) → ℝ}
    (ha : Allowed n (Q/r^2) y) (hp : μ/r^n < factor y) :
    ∃ R : ℝ, R < r ∧ Fits n k μ Q R := by
  have hr := h.1
  let z := fun (t : ℝ) (i : Option (Fin k)) => t^2*y i
  have he : z 1 = y := by ext; simp [z]
  have hc : ContinuousAt (fun t => heat n (z t)) 1 :=
    heat_continuous (u:=z) n (fun i => by unfold z; fun_prop) (he.symm ▸ ha.1)
  have ht : ∀ᶠ t in 𝓝 (1:ℝ), 0 < heat n (z t) :=
    hc.eventually (lt_mem_nhds (by simpa only [he] using ha.2.2))
  have hprod : Continuous (fun t => factor (z t)) := by
    unfold factor z
    refine continuous_finsetProd _ ?_
    intro i _
    fun_prop
  have hv : ∀ᶠ t in 𝓝 (1:ℝ), μ/r^n*t^n < factor (z t) :=
    (show ContinuousAt (fun t : ℝ => μ/r^n*t^n) 1 by fun_prop).tendsto.eventually_lt
      hprod.continuousAt.tendsto (by simpa only [he,one_pow,mul_one] using hp)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,hT,hp'⟩ := (hnear.and ((ht.and hv).filter_mono nhdsWithin_le_nhds)).exists
  have ht0 := zero_lt_one.trans ht1
  have hR := div_pos hr ht0
  have hlt : r/t < r := by rw [div_lt_iff₀ ht0]; nlinarith
  have hlo := ((axisMass_mono hn hQ) hR.le hr.le hlt).le.trans (fits_lower hn h)
  rw [axisMass_formula hn Q hR,← le_div_iff₀ (by positivity)] at hlo
  have hz : Allowed n (Q/(r/t)^2) (z t) := by
    refine ⟨fun i => mul_nonneg (sq_nonneg _) (ha.1 i),?_,hT⟩
    unfold total z
    rw [← mul_sum,show ∑ i, y i = Q/r^2 from ha.2.1]
    field_simp
  refine ⟨r/t,hlt,hR,interpolate (by positivity) hz hlo ?_⟩
  rw [div_pow,div_div_eq_mul_div]
  rw [div_mul_eq_mul_div] at hp'
  exact hp'.le

/-- The minimum-radius criterion tests exactly the admissibility of the equal split. -/
theorem least_radius_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {μ Q r : ℝ} (hQ : 0 ≤ Q) :
    IsLeast {R | Fits n k μ Q R} r ↔
      0 < r ∧ excess n k (Q/r^2) < 0 ∧ μ/r^n = boost k (Q/r^2)^(k+1) := by
  have hk : 1 ≤ k := by omega
  constructor
  · rintro ⟨h,hl⟩
    have hfit : Fits n k μ Q r := h
    have hs : 0 ≤ Q/r^2 := by positivity
    have htest := (product_iff hd hk hs _).mp hfit.2
    have hmax : ∀ b : ℝ, μ/r^n < b → ¬ Test n k (Q/r^2) b := by
      intro b hb hyes
      obtain ⟨y,ha,hp⟩ := (product_iff hd hk hs _).mpr hyes
      obtain ⟨R,hR,hR'⟩ := smaller_of_slack hn hQ hfit ha (hb.trans_eq hp.symm)
      exact hR.not_ge (hl hR')
    obtain ⟨lo,hi⟩ := htest
    split at hi
    · rename_i he
      refine ⟨hfit.1,he,hi.eq_or_lt.resolve_right (fun hlt => ?_)⟩
      exact hmax _ hlt ⟨lo.trans hi,by rw [ite_eq_left he]⟩
    · rename_i he
      obtain ⟨b,hb,hb'⟩ := exists_between hi
      exact (hmax b hb ⟨lo.trans hb.le,by rwa [ite_eq_right he]⟩).elim
  · rintro ⟨hr,he,hp⟩
    have hs : 0 ≤ Q/r^2 := by positivity
    refine ⟨⟨hr,splitSpin k (boost k (Q/r^2)) (boost k (Q/r^2)),balanced hs he,?_⟩,?_⟩
    · rw [split_factor,mul_comm,← pow_succ,hp]
    · intro R hR
      by_contra! hl
      obtain ⟨y,ha,hy⟩ := dilute (show Fits n k μ Q R from hR) hl
      have hu : factor y ≤ boost k (total y)^(k+1) := reverse_isoperimetric (by simp) ha.1
      rw [ha.2.1,← hp] at hu
      exact hy.not_ge hu

/-- Explicit volume at a prescribed radius. -/
def atRadius (n : ℕ) (ω M Jsq r : ℝ) :=
  ω/((n:ℝ)+2) * (reducedMass n ω M * (r^2 + normSq n M Jsq / ((n:ℝ)+1)))

lemma radius_atRadius (n : ℕ) {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq r : ℝ) :
    radiusSq n ω M Jsq (atRadius n ω M Jsq r) = r^2 := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  unfold atRadius radiusSq
  field_simp
  ring

theorem greatest_volume {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) :
    ∃ r : ℝ, 0 < r ∧ axisMass n (normSq n M Jsq) r = reducedMass n ω M ∧
      IsGreatest {V | AtVolume n k ω M Jsq V} (atRadius n ω M Jsq r) := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  have hQ : 0 ≤ normSq n M Jsq := by unfold normSq; positivity
  obtain ⟨r,hr,he,_,_,hmax⟩ := greatest_radius k hn hμ hQ
  have h := atVolume_iff_fits (n:=n) (k:=k) (by omega) (by omega) hω hM Jsq
  refine ⟨r,hr,he,(h _).mpr ⟨r,hmax.1,radius_atRadius n hω hM Jsq r⟩,?_⟩
  intro V hV
  obtain ⟨R,hR,hs⟩ := (h V).mp hV
  apply (radiusSq_mono n hω hM Jsq).le_iff_le.mp
  rw [hs,radius_atRadius n hω hM]
  exact pow_le_pow_left₀ hR.1.le (hmax.2 hR) 2

theorem least_volume_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) (V : ℝ) :
    IsLeast {W | AtVolume n k ω M Jsq W} V ↔
      ∃ r : ℝ, 0 < r ∧ excess n k (normSq n M Jsq/r^2) < 0 ∧
        reducedMass n ω M/r^n = boost k (normSq n M Jsq/r^2)^(k+1) ∧
        V = atRadius n ω M Jsq r := by
  have hQ : 0 ≤ normSq n M Jsq := by unfold normSq; positivity
  have h := atVolume_iff_fits (n:=n) (k:=k) (by omega) (by omega) hω hM Jsq
  have hm := radiusSq_mono n hω hM Jsq
  constructor
  · rintro ⟨hV,hmin⟩
    obtain ⟨r,hr,hs⟩ := (h V).mp hV
    have he : V = atRadius n ω M Jsq r := hm.injective (hs.trans (radius_atRadius n hω hM Jsq r).symm)
    have hleast : IsLeast {R | Fits n k (reducedMass n ω M) (normSq n M Jsq) R} r := by
      refine ⟨hr,?_⟩
      intro R hR
      have hlt := hm.monotone (hmin ((h _).mpr ⟨R,hR,radius_atRadius n hω hM Jsq R⟩))
      rw [hs,radius_atRadius n hω hM] at hlt
      have hfr : Fits n k (reducedMass n ω M) (normSq n M Jsq) R := hR
      exact (pow_le_pow_iff_left₀ hr.1.le hfr.1.le (by decide : (2:ℕ) ≠ 0)).mp hlt
    obtain ⟨hr',he',hp⟩ := (least_radius_iff hn hd hQ).mp hleast
    exact ⟨r,hr',he',hp,he⟩
  · rintro ⟨r,hr,he,hp,rfl⟩
    have hleast := (least_radius_iff (μ:=reducedMass n ω M) hn hd hQ (r:=r)).mpr ⟨hr,he,hp⟩
    refine ⟨(h _).mpr ⟨r,hleast.1,radius_atRadius n hω hM Jsq r⟩,?_⟩
    intro W hW
    obtain ⟨R,hR,hs⟩ := (h W).mp hW
    apply hm.le_iff_le.mp
    rw [radius_atRadius n hω hM,hs]
    exact pow_le_pow_left₀ hr.le (hleast.2 hR) 2

end MP.Spectrum
