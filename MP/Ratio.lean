module

public import MP.Six

/-!
# Fixed ratios with two nonextremal equalities in six dimensions

Write s = x₁+x₂ > 0 and q = x₁x₂ / s². With t = √(1+s/4), the positive
branch of equality becomes q = curve t. Its peak is followed by an open
endpoint at zero temperature.
-/
@[expose] public section

noncomputable section
namespace MP.Ratio
open Real Set

def Roots (q s : ℝ) : Prop :=
  0 < s ∧ q*s^2 < s+3 ∧ 64*(1+s+q*s^2)^2 = (4+s)^3

def curve (t : ℝ) : ℝ := (t^2-3*t-3)/(16*(t-1)*(t+1)^2)
def peak : ℝ := (7+√65)/2

lemma peak_bounds : 7 < peak ∧ peak < 31/4 := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 65)
  have h₀ := sqrt_nonneg (65:ℝ)
  unfold peak
  constructor <;> nlinarith

lemma peak_sq : peak^2 = 7*peak+4 := by
  unfold peak
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 65)]

lemma peak_value : curve peak = (109-13*√65)/1024 := by
  have h₁ : 0 < peak - 1 := by linarith [peak_bounds.1]
  have h₂ : 0 < peak + 1 := by linarith [peak_bounds.1]
  have h : ((109:ℝ)-13*√65)/1024 = (100-13*peak)/512 := by unfold peak; ring
  rw [h,curve]
  field_simp
  linarith [peak_sq,congrArg (fun y : ℝ => peak*y) peak_sq,
    congrArg (fun y : ℝ => peak^2*y) peak_sq]

lemma curve_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt curve (t*((peak-t)*(t+peak-7))/(16*(t-1)^2*(t+1)^3)) t := by
  have h₁ : 0 < t-1 := by linarith
  have h₂ : 0 < t+1 := by linarith
  have h := hasDerivAt_id' t
  have hn := ((h.pow 2).sub (h.const_mul (3:ℝ))).sub_const (3:ℝ)
  have hd := ((h.sub_const (1:ℝ)).const_mul (16:ℝ)).mul ((h.add_const (1:ℝ)).pow 2)
  have he := hn.div hd (by dsimp; positivity)
  rw [show (peak-t)*(t+peak-7) = -t^2+7*t+4 by linarith [peak_sq]]
  convert he using 1
  · rfl
  norm_num
  field_simp
  ring

lemma curve_cont : ContinuousOn curve (Ioi 1) :=
  fun _ ht => (curve_deriv ht).continuousAt.continuousWithinAt

lemma rising : StrictMonoOn curve (Ioc 1 peak) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (curve_cont.mono (fun _ hx => hx.1)) ?_
  rw [interior_Ioc]
  intro t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht.1
  have ht₁ := sub_pos.mpr ht.1
  have ht₂ := sub_pos.mpr ht.2
  have ht₃ : 0 < t+peak-7 := by linarith [peak_bounds.1]
  rw [(curve_deriv ht.1).deriv]
  positivity

lemma falling : StrictAntiOn curve (Ici peak) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici peak) (curve_cont.mono ?_) ?_
  · intro t ht
    change peak ≤ t at ht
    change 1 < t
    linarith [peak_bounds.1]
  rw [interior_Ici]
  intro t ht
  change peak < t at ht
  have ht₁ : 1 < t := by linarith [peak_bounds.1]
  have ht₀ := zero_lt_one.trans ht₁
  have ht₂ := sub_pos.mpr ht₁
  have ht₃ : 0 < t+peak-7 := by linarith [peak_bounds.1]
  rw [(curve_deriv ht₁).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg ht₀ (mul_neg_of_neg_of_pos (sub_neg.mpr ht) ht₃)) (by positivity)

lemma two_curve_iff {q b : ℝ} (hq : 0 ≤ q) (hb : peak < b) :
    (∃ t u : ℝ, 1 < t ∧ t < u ∧ u < b ∧ curve t = q ∧ curve u = q) ↔
    curve b < q ∧ q < curve peak := by
  have h₂ : 2 < peak := by linarith [peak_bounds.1]
  have h₁ : 1 < peak := by linarith
  constructor
  · rintro ⟨t,u,ht,htu,hub,he,hf⟩
    have htp : t < peak := by
      by_contra! h
      exact (falling h (h.trans htu.le) htu).ne (hf.trans he.symm)
    have hpu : peak < u := by
      by_contra! h
      exact (rising ⟨ht,htp.le⟩ ⟨ht.trans htu,h⟩ htu).ne (he.trans hf.symm)
    exact ⟨(falling hpu.le hb.le hub).trans_eq hf,
      he.symm.trans_lt (rising ⟨ht,htp.le⟩ ⟨h₁,le_rfl⟩ htp)⟩
  · rintro ⟨hlo,hhi⟩
    have hc : curve 2 < 0 := by norm_num [curve]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc h₂.le
      (curve_cont.mono (fun _ hx => lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hx.1))
      (show q ∈ Icc (curve 2) (curve peak) from ⟨hc.le.trans hq,hhi.le⟩)
    obtain ⟨u,hu,hf⟩ := intermediate_value_Icc' hb.le
      (curve_cont.mono (fun _ hx => h₁.trans_le hx.1))
      (show q ∈ Icc (curve b) (curve peak) from ⟨hlo.le,hhi.le⟩)
    have htp := ht.2.lt_of_ne (by intro h; rw [h] at he; linarith)
    have hpu := hu.1.lt_of_ne (by intro h; rw [← h] at hf; linarith)
    have hub := hu.2.lt_of_ne (by intro h; rw [h] at hf; linarith)
    exact ⟨t,u,by linarith [ht.1],htp.trans hpu,hub,he,hf⟩

lemma endpoint_cut {U s : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) (hs : 0 < s) :
    (4+s)^3 < 64*(4+2*s)^2 ↔ s < U := by
  have h₁ : 0 < U^2-244*U-976 :=
    pos_of_mul_pos_left (by linarith : 0 < (U^2-244*U-976)*U) hU.le
  have h₂ : 0 < U-244 :=
    pos_of_mul_pos_left (by linarith : 0 < (U-244)*U) hU.le
  have hp : 0 < s^2+(U-244)*s+(U^2-244*U-976) := by positivity
  have he : (4+s)^3-64*(4+2*s)^2 =
      (s-U)*(s^2+(U-244)*s+(U^2-244*U-976)) := by linarith
  rw [← sub_neg,he]
  constructor
  · intro h
    by_contra! h'
    exact (mul_nonneg (sub_nonneg.mpr h') hp.le).not_gt h
  · exact fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) hp

lemma equality_heat {U s q : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) (hs : 0 < s) (hq : 0 ≤ q)
    (he : 64*(1+s+q*s^2)^2 = (4+s)^3) :
    q*s^2 < s+3 ↔ s < U := by
  rw [← endpoint_cut hU hu hs,← he,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 64),
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)]
  constructor <;> intro h <;> linarith

def load (t : ℝ) := 4*(t^2-1)
def point (s : ℝ) := √(1+s/4)

lemma load_mono : StrictMonoOn load (Ici 1) := by
  intro t ht u _ h
  have h₀ : 0 ≤ t := zero_le_one.trans ht
  unfold load
  linarith [pow_lt_pow_left₀ h h₀ (by decide : (2:ℕ) ≠ 0)]

lemma load_pos {t : ℝ} (ht : 1 < t) : 0 < load t := by
  have h := load_mono (show (1:ℝ) ∈ Ici 1 from le_rfl) ht.le ht
  simpa only [load,one_pow,sub_self,mul_zero] using h

lemma point_spec {s : ℝ} (hs : 0 < s) : 1 < point s ∧ load (point s) = s := by
  have hp : point s ^ 2 = 1+s/4 := sq_sqrt (by positivity)
  have hn : 0 ≤ point s := sqrt_nonneg _
  unfold load
  exact ⟨by nlinarith,by linarith⟩

lemma parametrize {q s t : ℝ} (hq : 0 ≤ q) (ht : 1 < t) (hl : load t = s) :
    64*(1+s+q*s^2)^2 = (4+s)^3 ↔ curve t = q := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have ht₁ := sub_pos.mpr ht
  have hs : 0 < s := hl ▸ load_pos ht
  have he : 1+s+curve t*s^2 = t^3 := by
    rw [← hl,load,curve]
    field_simp
    ring
  have hv : 64*(t^3)^2 = (4+s)^3 := by rw [← hl,load]; ring
  constructor
  · intro h
    have hh : (1+s+q*s^2)^2 = (t^3)^2 := by linarith
    have eq := (pow_left_inj₀ (by positivity : 0 ≤ 1+s+q*s^2)
      (by positivity : 0 ≤ t^3) (by decide : (2:ℕ) ≠ 0)).mp hh
    apply mul_right_cancel₀ (by positivity : s^2 ≠ 0)
    linarith
  · intro h
    rw [← h,he,hv]

lemma endpoint_value {U : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) :
    curve (point U) = (U+3)/U^2 := by
  obtain ⟨ht,he⟩ := point_spec hU
  apply (parametrize (by positivity : 0 ≤ (U+3)/U^2) ht he).mp
  rw [div_mul_cancel₀ _ (by positivity : U^2 ≠ 0)]
  linarith

lemma roots_iff {U s q t : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) (hq : 0 ≤ q)
    (ht : 1 < t) (hl : load t = s) :
    Roots q s ↔ t < point U ∧ curve t = q := by
  have hs : 0 < s := hl ▸ load_pos ht
  obtain ⟨hb,hb'⟩ := point_spec hU
  have hm : s < U ↔ t < point U := by
    rw [← load_mono.lt_iff_lt ht.le hb.le,hl,hb']
  constructor
  · rintro ⟨_,hf,he⟩
    exact ⟨hm.mp ((equality_heat hU hu hs hq he).mp hf),(parametrize hq ht hl).mp he⟩
  · rintro ⟨hf,h⟩
    have he := (parametrize hq ht hl).mpr h
    exact ⟨hs,(equality_heat hU hu hs hq he).mpr (hm.mpr hf),he⟩

lemma peak_before {U : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) :
    peak < point U := by
  have h₀ : (244:ℝ) < U := by
    have h₁ : 0 < (U-244)*U^2 := by linarith
    linarith [pos_of_mul_pos_left h₁ (sq_nonneg U)]
  obtain ⟨hb,he⟩ := point_spec hU
  have hp : 1 ≤ peak := by linarith [peak_bounds.1]
  apply (load_mono.lt_iff_lt hp hb.le).mp
  rw [he,load]
  linarith [peak_sq,peak_bounds.2]

/-- Both endpoints are open. At the lower endpoint one of the two solutions
is extremal. At the upper endpoint the two solutions coalesce. -/
theorem two_positive_iff {U q : ℝ} (hU : 0 < U)
    (hu : U^3-244*U^2-976*U-960 = 0) (hq : 0 ≤ q) :
    (∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ Roots q s₁ ∧ Roots q s₂) ↔
    (U+3)/U^2 < q ∧ q < (109-13*√65)/1024 := by
  rw [← endpoint_value hU hu,← peak_value,← two_curve_iff hq (peak_before hU hu)]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨ht,hta⟩ := point_spec ha.1
    obtain ⟨hv,hvb⟩ := point_spec hb.1
    have htq := (roots_iff hU hu hq ht hta).mp ha
    have hvq := (roots_iff hU hu hq hv hvb).mp hb
    have htv := (load_mono.lt_iff_lt ht.le hv.le).mp (by rwa [hta,hvb])
    exact ⟨point a,point b,ht,htv,hvq.1,htq.2,hvq.2⟩
  · rintro ⟨t,v,ht,htv,hv,he,hf⟩
    have hv₁ := ht.trans htv
    exact ⟨load t,load v,load_mono ht.le hv₁.le htv,
      (roots_iff hU hu hq ht rfl).mpr ⟨htv.trans hv,he⟩,
      (roots_iff hU hu hq hv₁ rfl).mpr ⟨hv,hf⟩⟩

/-- A direction (u,v) represents the two squared spin fractions. The signs
of the aᵢ can be chosen independently when realizing xᵢ = (aᵢ/r)². -/
def RayTie (r u v s : ℝ) : Prop :=
  let x := fun i : Bool => if i then u*s else v*s
  0 < s ∧ 0 < heat 3 x / (4*π*r) ∧ Outer 3 x ∧
    volumeRadius 3 r (factor x) (total x) = massRadius 3 r (factor x)

lemma radius_eq {r p s : ℝ} (hr : 0 < r) (hp : 0 < p) (hs : 0 ≤ s) :
    volumeRadius 3 r p s = massRadius 3 r p ↔ 64*p^2 = (4+s)^3 := by
  have hb := boost_pos 3 hs
  have hm : 0 < mass 3 r p := by unfold mass; positivity
  have hv : 0 < volume 3 r p s := by unfold volume; positivity
  have he : mass 3 r p ^ 5 - volume 3 r p s ^ 3 =
      (r^15*p^3/64)*(64*p^2-(4+s)^3) := by
    unfold mass volume boost
    push_cast
    ring
  have h₁ := root_le_iff (d:=5) (e:=3) hv hm (by decide) (by decide)
  have h₂ := root_le_iff (d:=3) (e:=5) hm hv (by decide) (by decide)
  constructor
  · intro h
    have hh := le_antisymm (h₂.mp h.ge) (h₁.mp h.le)
    rw [hh,sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by positivity))
  · intro h
    rw [h,sub_self,mul_zero] at he
    have hh := sub_eq_zero.mp he
    exact le_antisymm (h₁.mpr hh.ge) (h₂.mpr hh.le)

lemma rayTie_iff {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : u+v = 1) (s : ℝ) : RayTie r u v s ↔ Roots (u*v) s := by
  let x := fun i : Bool => if i then u*s else v*s
  by_cases hs : 0 < s
  · have h₁ := mul_nonneg hu hs.le
    have h₂ := mul_nonneg hv hs.le
    have hx : ∀ i, 0 ≤ x i := by
      intro i
      cases i
      · exact h₂
      · exact h₁
    have hS : u*s+v*s = s := by rw [← add_mul,hsum,one_mul]
    have hP : u*s*(v*s) = u*v*s^2 := by ring
    have ht : 0 < heat 3 x ↔ u*v*s^2 < s+3 := by
      have h := (six_two_axes h₁ h₂).1
      rw [hS,hP] at h
      exact h
    have ht' : 0 < heat 3 x / (4*π*r) ↔ 0 < heat 3 x := by
      rw [lt_div_iff₀ (by positivity),zero_mul]
    have hm := radius_eq hr (factor_pos hx) (total_nonneg hx)
    have hs' : total x = s := by simpa [total,x] using hS
    have hp' : factor x = 1+s+u*v*s^2 := by
      simp only [factor,Fintype.prod_bool,x,ite_true,Bool.false_eq_true,ite_false]
      linarith
    have he : 64*(factor x)^2 = (4+total x)^3 ↔ 64*(1+s+u*v*s^2)^2 = (4+s)^3 := by
      rw [hs',hp']
    constructor
    · rintro ⟨_,hT,_,h⟩
      exact ⟨hs,ht.mp (ht'.mp hT),he.mp (hm.mp h)⟩
    · rintro ⟨_,hT,h⟩
      exact ⟨hs,ht'.mpr (ht.mpr hT),outer_of_heat hx (ht.mpr hT),hm.mpr (he.mpr h)⟩
  · exact ⟨fun h => (hs h.1).elim,fun h => (hs h.1).elim⟩

/-- The threshold is independent of the radial scale. Both temperatures
and both outer horizon conditions refer to the states in the equalities. -/
theorem two_outer_iff {U r u v : ℝ} (hU : 0 < U)
    (hp : U^3-244*U^2-976*U-960 = 0)
    (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u+v = 1) :
    (∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ RayTie r u v s₁ ∧ RayTie r u v s₂) ↔
    (U+3)/U^2 < u*v ∧ u*v < (109-13*√65)/1024 := by
  simp only [rayTie_iff hr hu hv hsum]
  exact two_positive_iff hU hp (mul_nonneg hu hv)

end MP.Ratio
