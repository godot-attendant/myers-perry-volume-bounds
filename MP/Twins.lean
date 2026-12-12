module

public import MP.Six

/-! Two explicit D=6 states of identical mass and angular momentum norm.
T, the outer horizon and the direction of the two strict comparisons
are checked on the same squared rotation parameters. -/
@[expose] public section

noncomputable section
namespace MP
open Real Finset

def spinVector {ι : Type*} (r : ℝ) (a : ι → ℝ) (i : ι) : ℝ := spin r (a i)

lemma spin_norm {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (a : ι → ℝ) :
    r^2 * total (spinVector r a) = ∑ i, (a i)^2 := by
  rw [total,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold spinVector spin
  field_simp

/-- Flat-space volume in terms of the mass, radius and squared norm of the aᵢ. -/
theorem volume_by_norm {ι : Type*} [Fintype ι] (n : ℕ) {r : ℝ} (hr : 0 < r) (a : ι → ℝ) :
    let x := spinVector r a
    volume n r (factor x) (total x) =
      mass n r (factor x) * (r^2 + (∑ i, (a i)^2) / ((n:ℝ)+1)) := by
  intro x
  rw [← spin_norm hr a]
  unfold x volume mass boost
  rw [pow_add]
  ring

def firstA (i : Bool) := if i then √56 else 0
def secondA (i : Bool) := if i then √((448+√197905)/16) else √((448-√197905)/16)

lemma first_values :
    let x := spinVector 1 firstA
    total x = 56 ∧ factor x = 57 ∧ heat 3 x = 59/57 := by
  norm_num [spinVector,spin,firstA,total,factor,heat,Fintype.sum_bool,Fintype.prod_bool,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 56)]

lemma second_values :
    let x := spinVector (3/4) secondA
    total x = 896/9 ∧ factor x = 1216/9 ∧ heat 3 x = 153/304 := by
  intro x
  have hsq := sq_sqrt (by norm_num : (0:ℝ) ≤ 197905)
  have h₁ : 0 ≤ ((448:ℝ)-√197905)/16 := by
    nlinarith [sq_nonneg (√197905-448)]
  have hy : x true = (448+√197905)/9 := by
    unfold x spinVector spin secondA
    simp only [ite_true,div_pow,sq_sqrt (by positivity : 0 ≤ ((448:ℝ)+√197905)/16)]
    ring
  have hz : x false = (448-√197905)/9 := by
    unfold x spinVector spin secondA
    simp only [Bool.false_eq_true,ite_false,div_pow,sq_sqrt h₁]
    ring
  have hs : x true+x false = 896/9 := by rw [hy,hz]; ring
  have hp : x true*x false = 311/9 := by rw [hy,hz]; nlinarith
  have hm : (1+x true)*(1+x false) = 1216/9 := by linarith
  have hyt : 0 ≤ x true := sq_nonneg _
  have hzt : 0 ≤ x false := sq_nonneg _
  have ht : 3-2*(x true/(1+x true)+x false/(1+x false)) = 153/304 := by
    field_simp
    linarith
  simp only [total,factor,heat,Fintype.sum_bool,Fintype.prod_bool,Nat.cast_ofNat]
  exact ⟨hs,hm,ht⟩

/-- A strict counterexample and a strict positive control with the same μ and ∑ aᵢ². -/
theorem equal_mass_pair :
    let x := spinVector 1 firstA
    let y := spinVector (3/4) secondA
    mass 3 1 (factor x) = 57 ∧ mass 3 (3/4) (factor y) = 57 ∧
    (∑ i, firstA i ^ 2) = 56 ∧ (∑ i, secondA i ^ 2) = 56 ∧
    Outer 3 x ∧ Outer 3 y ∧ 0 < heat 3 x ∧ 0 < heat 3 y ∧
    volume 3 1 (factor x) (total x) = 855 ∧
    volume 3 (3/4) (factor y) (total y) = 13281/16 ∧
    volumeRadius 3 (3/4) (factor y) (total y) < root 3 57 ∧
    root 3 57 < volumeRadius 3 1 (factor x) (total x) := by
  intro x y
  obtain ⟨sx,px,tx⟩ := first_values
  obtain ⟨sy,py,ty⟩ := second_values
  have hx : 0 < heat 3 x := tx.symm ▸ (by norm_num : (0:ℝ) < 59/57)
  have hy : 0 < heat 3 y := ty.symm ▸ (by norm_num : (0:ℝ) < 153/304)
  have ox : Outer 3 x := outer_of_heat (fun _ => sq_nonneg _) hx
  have oy : Outer 3 y := outer_of_heat (fun _ => sq_nonneg _) hy
  have nx := spin_norm (by norm_num : (0:ℝ) < 1) firstA
  have ny := spin_norm (by norm_num : (0:ℝ) < 3/4) secondA
  rw [sx] at nx
  rw [sy] at ny
  norm_num at nx ny
  refine ⟨?_,?_,by rw [Fintype.sum_bool]; exact nx.symm,
    by rw [Fintype.sum_bool]; exact ny.symm,ox,oy,hx,hy,?_,?_,?_,?_⟩
  · norm_num [mass,x,px]
  · norm_num [mass,y,py]
  · norm_num [volume,boost,x,px,sx]
  · norm_num [volume,boost,y,py,sy]
  · unfold volumeRadius
    rw [not_le.symm,root_le_iff (by positivity) (by unfold volume boost y; rw [py,sy]; positivity)
      (by decide) (by decide)]
    norm_num [volume,boost,y,py,sy]
  · unfold volumeRadius
    rw [not_le.symm,root_le_iff (by unfold volume boost x; rw [px,sx]; positivity) (by positivity)
      (by decide) (by decide)]
    norm_num [volume,boost,x,px,sx]

end MP
