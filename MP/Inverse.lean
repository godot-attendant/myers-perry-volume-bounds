module

public import MP.Physical
public import MP.Range

/-!
# Inverting the volume at prescribed mass and squared angular momentum norm

A purely algebraic test, valid at every temperature strictly above zero.
The candidate V in the statement is a pressure derivative at fixed charges.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset Physical Angular Adiabatic

/-- Q is the sum of squares of the dimensional rotation parameters. -/
def normSq (n : ℕ) (M Jsq : ℝ) := (((n:ℝ)+1)/(2*M))^2 * Jsq

def radiusSq (n : ℕ) (ω M Jsq V : ℝ) :=
  (((n:ℝ)+2)*V/ω) / reducedMass n ω M - normSq n M Jsq / ((n:ℝ)+1)

def Fits (n k : ℕ) (μ Q r : ℝ) : Prop :=
  0 < r ∧ ∃ x : Option (Fin k) → ℝ, Allowed n (Q/r^2) x ∧ factor x = μ/r^n

/-- Existence at an individual value of V. The horizon, charges and response
all use the same signed rotation parameters. -/
def AtVolume (n k : ℕ) (ω M Jsq V : ℝ) : Prop :=
  ∃ (r : ℝ) (a : Option (Fin k) → ℝ),
    let j := fun i => a i / r
    0 < r ∧ Outer n (squares j) ∧ 0 < heat n (squares j) / (4*π*r) ∧
    physicalMass n ω r j 0 = M ∧ (∑ i, (momentum n M (a i))^2) = Jsq ∧
    Response n ω r j V

lemma norm_total {ι : Type*} [Fintype ι] (n : ℕ) {M r : ℝ} (hM : 0 < M)
    (hr : 0 < r) (Jsq : ℝ) (a : ι → ℝ) :
    (∑ i, (momentum n M (a i))^2) = Jsq ↔
      total (spinVector r a) = normSq n M Jsq/r^2 := by
  rw [eq_div_iff (by positivity),mul_comm,spin_norm hr,normSq,← angular_norm n hM a]
  exact (mul_right_inj' (by positivity)).symm

lemma response_radius {ι : Type*} [Fintype ι] (n : ℕ) {ω M r : ℝ}
    (hω : 0 < ω) (hM : 0 < M) (hr : 0 < r)
    (j : ι → ℝ) (Jsq V : ℝ) (hm : factor (squares j) = reducedMass n ω M/r^n)
    (hs : total (squares j) = normSq n M Jsq/r^2) :
    Response n ω r j V ↔ radiusSq n ω M Jsq V = r^2 := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  rw [response_iff n ω hr j V,volume,boost,hm,hs,radiusSq,pow_add]
  rw [sub_eq_iff_eq_add,div_eq_iff hμ.ne',div_eq_iff hω.ne',mul_comm ((n:ℝ)+2) V,
    ← eq_div_iff (by positivity : (n:ℝ)+2 ≠ 0)]
  field_simp

theorem atVolume_iff_fits {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq V : ℝ) :
    AtVolume n k ω M Jsq V ↔ ∃ r : ℝ, Fits n k (reducedMass n ω M) (normSq n M Jsq) r ∧
      radiusSq n ω M Jsq V = r^2 := by
  constructor
  · rintro ⟨r,a,hr,_,ht,hm,hj,hV⟩
    let j := fun i => a i / r
    let x := squares j
    have hp : factor x = reducedMass n ω M/r^n := by
      rw [eq_div_iff (by positivity),mul_comm]
      exact (reduced_mass_iff n hω hr M j).mp hm
    have hs : total x = normSq n M Jsq/r^2 := (norm_total n hM hr Jsq a).mp hj
    have hT : 0 < heat n x := by
      rw [lt_div_iff₀ (by positivity),zero_mul] at ht
      exact ht
    exact ⟨r,⟨hr,x,⟨squares_nonneg _,hs,hT⟩,hp⟩,
      (response_radius n hω hM hr j Jsq V hp hs).mp hV⟩
  · rintro ⟨r,⟨hr,x,ha,hp⟩,hV⟩
    obtain ⟨a,hx,ho,ht,_⟩ := ha.realize hn hk hr
    let j := fun i => a i / r
    have he : squares j = x := funext hx
    have hm : factor (squares j) = reducedMass n ω M/r^n := by rwa [he]
    have hs : total (squares j) = normSq n M Jsq/r^2 := he.symm ▸ ha.2.1
    refine ⟨r,a,hr,?_,?_,(reduced_mass_iff n hω hr M j).mpr ?_,
      (norm_total n hM hr Jsq a).mpr hs,(response_radius n hω hM hr j Jsq V hm hs).mpr hV⟩
    · change Outer n (squares j)
      rwa [he]
    · change 0 < heat n (squares j) / (4*π*r)
      rwa [he]
    · rw [mass,hm,mul_div_cancel₀ _ (by positivity)]

lemma inverse_radius {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (Jsq V : ℝ) :
    AtVolume n k ω M Jsq V ↔ Fits n k (reducedMass n ω M) (normSq n M Jsq)
      (√(radiusSq n ω M Jsq V)) := by
  rw [atVolume_iff_fits hn hk hω hM]
  constructor
  · rintro ⟨r,hr,he⟩
    rwa [he,sqrt_sq hr.1.le]
  · intro h
    exact ⟨_,h,(sq_sqrt (sqrt_pos.mp h.1).le).symm⟩

/-- All attainable thermodynamic volumes in terms of a square root test.
No spin components or optimization variables remain on the right. -/
theorem volume_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {ω M Jsq : ℝ} (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) (V : ℝ) :
    let R := radiusSq n ω M Jsq V
    AtVolume n k ω M Jsq V ↔
      0 < R ∧ Test n k (normSq n M Jsq/R) (reducedMass n ω M/(√R)^n) := by
  intro R
  rw [inverse_radius (n:=n) (k:=k) (by omega) (by omega) hω hM,Fits,sqrt_pos]
  refine and_congr_right fun hR => ?_
  change 0 < R at hR
  have hs : 0 ≤ normSq n M Jsq/R := by unfold normSq; positivity
  rw [sq_sqrt hR.le]
  exact product_iff hd (by omega) hs _

end MP.Spectrum
