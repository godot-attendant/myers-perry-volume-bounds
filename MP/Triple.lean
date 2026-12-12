module

public import MP.Twins

/-! An exact six-dimensional radius criterion and three nonstatic states at
the same reduced mass and squared norm of the rotation parameters. -/
@[expose] public section

noncomputable section
namespace MP
open Real Finset

/-- A nonextremal outer horizon at the stated radius with the given reduced
mass and sum of squared rotation parameters. -/
def SixState (r μ q : ℝ) (a : Bool → ℝ) : Prop :=
  let x := spinVector r a
  (∑ i, (a i)^2) = q ∧ mass 3 r (factor x) = μ ∧ 0 < heat 3 x ∧ Outer 3 x

lemma six_radius_identities {r q : ℝ} (hr : 0 < r) (a : Bool → ℝ)
    (hq : (∑ i, (a i)^2) = q) :
    let x := spinVector r a
    let μ := mass 3 r (factor x)
    (a true)^2 * (a false)^2 = r*(μ-r^3-q*r) ∧
    heat 3 x * μ = 4*r^3+2*q*r-μ ∧
    volume 3 r (factor x) (total x) = μ*(r^2+q/4) := by
  intro x μ
  have hsum : r^2 * (x true + x false) = q := by
    simpa only [total,Fintype.sum_bool] using (spin_norm hr a).trans hq
  have hsq (i : Bool) : r^2 * x i = (a i)^2 := by
    unfold x spinVector spin
    field_simp
  refine ⟨?_,?_,?_⟩
  · rw [← hsq true, ← hsq false, ← hsum]
    simp only [μ,mass,factor,Fintype.prod_bool]
    ring
  · have hu : 0 ≤ x true := sq_nonneg _
    have hv : 0 ≤ x false := sq_nonneg _
    rw [← hsum]
    simp only [μ,mass,factor,heat,Fintype.prod_bool,Fintype.sum_bool,Nat.cast_ofNat]
    field_simp
    ring
  · have hv := volume_by_norm 3 hr a
    dsimp only at hv
    rw [hq,show ((3:ℕ):ℝ)+1 = 4 by norm_num] at hv
    exact hv

lemma six_axes_exist {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hd : 4*p ≤ q^2) :
    ∃ a : Bool → ℝ, (∑ i, (a i)^2) = q ∧ (a true)^2 * (a false)^2 = p := by
  let d := √(q^2-4*p)
  have hd₀ : 0 ≤ d := sqrt_nonneg _
  have hd₂ : d^2 = q^2 - 4*p := sq_sqrt (sub_nonneg.mpr hd)
  have hdq : d ≤ q := by
    by_contra! h
    linarith [pow_lt_pow_left₀ h hq (by decide : (2:ℕ) ≠ 0)]
  let a := fun i : Bool => if i then √((q+d)/2) else √((q-d)/2)
  have ha : (a true)^2 = (q+d)/2 := by
    simp only [a,ite_true,sq_sqrt (by positivity : 0 ≤ (q+d)/2)]
  have hb : (a false)^2 = (q-d)/2 := by
    simp only [a,Bool.false_eq_true,ite_false,sq_sqrt (by linarith : 0 ≤ (q-d)/2)]
  refine ⟨a,?_,?_⟩
  · rw [Fintype.sum_bool,ha,hb]
    ring
  · rw [ha,hb]
    linarith

/-- Exact characterization of the positive-temperature radius slice at
fixed reduced mass μ and squared spin norm q. The product p is a₁²a₂². -/
theorem six_radius_iff {r μ q : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hq : 0 ≤ q) :
    let p := r*(μ-r^3-q*r)
    (∃ a : Bool → ℝ, SixState r μ q a) ↔
      0 ≤ p ∧ 4*p ≤ q^2 ∧ μ < 4*r^3+2*q*r := by
  intro p
  constructor
  · rintro ⟨a,ha,hm,ht,_⟩
    have hid := six_radius_identities hr a ha
    dsimp only at hid
    rw [hm] at hid
    have hp : (a true)^2 * (a false)^2 = p := hid.1
    refine ⟨hp ▸ (by positivity),?_,?_⟩
    · rw [Fintype.sum_bool] at ha
      rw [← ha,← hp]
      linarith [sq_nonneg ((a true)^2 - (a false)^2)]
    · linarith [mul_pos ht hμ,hid.2.1]
  · rintro ⟨hp,hd,ht⟩
    obtain ⟨a,ha,he⟩ := six_axes_exist hq hp hd
    have hid := six_radius_identities hr a ha
    dsimp only at hid
    have hm : mass 3 r (factor (spinVector r a)) = μ := by
      have hz : r*(mass 3 r (factor (spinVector r a))-μ) = 0 := by
        unfold p at he
        linarith [hid.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr.ne')
    rw [hm] at hid
    have hT : 0 < heat 3 (spinVector r a) :=
      pos_of_mul_pos_left (by linarith [hid.2.1]) hμ.le
    exact ⟨a,ha,hm,hT,outer_of_heat (fun _ => sq_nonneg _) hT⟩

/-- A real two-spin state on the common μ=8000, q=1536 slice.
The parameters p, τ and V are the product of squared spins, 4πrT
and the reduced thermodynamic volume. -/
def SixSample (r p τ V : ℝ) : Prop :=
  ∃ a : Bool → ℝ,
    let x := spinVector r a
    SixState r 8000 1536 a ∧ (∀ i, a i ≠ 0) ∧ (a true)^2 * (a false)^2 = p ∧
    heat 3 x = τ ∧ volume 3 r (factor x) (total x) = V

lemma six_sample_of {r p τ V : ℝ} (hr : 0 < r)
    (he : r*(8000-r^3-1536*r) = p) (hp : 0 < p) (hd : 4*p ≤ 1536^2)
    (ht : 0 < τ) (hτ : 4*r^3+2*1536*r-8000 = τ*8000)
    (hv : 8000*(r^2+1536/4) = V) :
    SixSample r p τ V := by
  obtain ⟨a,ha⟩ := (six_radius_iff hr (by norm_num : (0:ℝ) < 8000)
    (by norm_num : (0:ℝ) ≤ 1536)).mpr ⟨he.symm ▸ hp.le,he.symm ▸ hd,by linarith⟩
  have hid := six_radius_identities hr a ha.1
  dsimp only at hid
  rw [ha.2.1,he] at hid
  refine ⟨a,ha,?_,hid.1,?_,hid.2.2.trans hv⟩
  · have hn : 0 < (a true)^2 * (a false)^2 := by rw [hid.1]; exact hp
    intro i
    cases i <;> intro hz <;> simp [hz] at hn
  · linarith [hid.2.1]

/-- One mass and one nonzero spin norm attain all three signs. The strict
comparisons and the equality refer to the same reduced volumes as the samples. -/
theorem three_signs_six :
    SixSample 3 10095 (331/2000) 3144000 ∧
    SixSample 4 7168 (71/125) 3200000 ∧
    SixSample 5 975 (393/400) 3272000 ∧
    root 5 3144000 < root 3 8000 ∧
    root 5 3200000 = root 3 8000 ∧
    root 3 8000 < root 5 3272000 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply six_sample_of <;> norm_num
  · apply six_sample_of <;> norm_num
  · apply six_sample_of <;> norm_num
  · rw [not_le.symm,root_le_iff (by positivity) (by positivity) (by decide) (by decide)]
    norm_num
  · apply le_antisymm <;>
      rw [root_le_iff (by positivity) (by positivity) (by decide) (by decide)] <;> norm_num
  · rw [not_le.symm,root_le_iff (by positivity) (by positivity) (by decide) (by decide)]
    norm_num

end MP
