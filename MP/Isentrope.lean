module

public import MP.Deform
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Kerr–AdS path through zero pressure at fixed S and all Jᵢ

The inputs are the Kerr–AdS charges in Dolan, arXiv:1308.5403, (10)–(19).
Use t = λ r₊² and y = a/r₊. The constants jᵢ = 2πJᵢ/S are the signed
dimensionless rotation parameters of the flat solution. At t=0 the pressure
is zero. A smooth extension to both sides is used only to take a derivative.
-/
@[expose] public section

noncomputable section
namespace MP.Adiabatic
open Real Finset Filter Topology

def disc (j t : ℝ) := (1+t)^2+4*t*j^2
def y (j t : ℝ) := 2*j/(1+t+√(disc j t))
def charge (z t : ℝ) := (1+t)*z/(1-t*z^2)
def cell (z t : ℝ) := (1+z^2)/(1-t*z^2)
def adjust (j t : ℝ) := (1+j^2)/(1+j*y j t)

@[simp] lemma disc_zero (j : ℝ) : disc j 0 = 1 := by simp [disc]
@[simp] lemma y_zero (j : ℝ) : y j 0 = j := by
  simp [y]
  ring

@[simp] lemma adjust_zero (j : ℝ) : adjust j 0 = 1 := by
  unfold adjust
  rw [y_zero, ← sq,div_self (by positivity)]

lemma y_deriv (j : ℝ) : HasDerivAt (y j) (-j*(1+j^2)) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hd : HasDerivAt (disc j) (2+4*j^2) 0 := by
    have he := (((h.const_add 1).fun_pow 2).add ((h.const_mul 4).mul_const (j^2)))
    convert he using 1
    · rfl
    norm_num
  have hs := hd.sqrt (by simp)
  rw [disc_zero, sqrt_one] at hs
  have ht := (hasDerivAt_const (0:ℝ) (2*j)).div ((h.const_add 1).add hs)
    (by norm_num)
  convert ht using 1
  · rfl
  simp
  ring

lemma adjust_deriv (j : ℝ) : HasDerivAt (adjust j) (j^2) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (1+j^2)).div
    (((y_deriv j).const_mul j).const_add 1) (by simp [← sq]; positivity)
  convert h using 1
  · rfl
  rw [y_zero, ← sq]
  field_simp
  ring

lemma charge_eventually (j : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1-t*(y j t)^2 ∧ charge (y j t) t = j ∧
      cell (y j t) t = 1+j*y j t := by
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), 0 < disc j t :=
    (show ContinuousAt (disc j) 0 by unfold disc; fun_prop).eventually
      (lt_mem_nhds (by simp))
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t :=
    (show ContinuousAt (fun t : ℝ => 1+t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have hy := (y_deriv j).continuousAt
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1-t*(y j t)^2 :=
    (show ContinuousAt (fun t => 1-t*(y j t)^2) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [hd,h1,h2] with t ht hp hr
  have he : (1+t)*y j t = j * (1-t*(y j t)^2) := by
    unfold y
    have hn : 0 < 1+t+√(disc j t) := by positivity
    field_simp
    have hsq := sq_sqrt ht.le
    unfold disc at *
    linear_combination -j * hsq
  refine ⟨hr,(div_eq_iff hr.ne').mpr he,?_⟩
  unfold cell
  rw [div_eq_iff hr.ne']
  linear_combination y j t * he

variable {ι : Type*} [Fintype ι]

def rPath (n : ℕ) (r : ℝ) (j : ι → ℝ) (t : ℝ) :=
  r * root (n+1) (∏ i, adjust (j i) t)

def adsArea (n : ℕ) (R : ℝ) (z : ι → ℝ) (t : ℝ) :=
  R^(n+1) * ∏ i, cell (z i) t

def adsMass (n : ℕ) (R : ℝ) (z : ι → ℝ) (t : ℝ) :=
  adsArea n R z t / R * (1+t) *
    (1 + (2*t/((n:ℝ)+1)) * ∑ i, (z i)^2 / (1-t*(z i)^2))

def massPath (n : ℕ) (r : ℝ) (j : ι → ℝ) (t : ℝ) :=
  adsMass n (rPath n r j t) (fun i => y (j i) t) t

def lambdaPath (n : ℕ) (r : ℝ) (j : ι → ℝ) (t : ℝ) := t / (rPath n r j t)^2

@[simp] lemma rPath_zero (n : ℕ) (r : ℝ) (j : ι → ℝ) : rPath n r j 0 = r := by
  simp [rPath,root]

omit [Fintype ι] in
lemma adjust_prod_deriv (j : ι → ℝ) (s : Finset ι) :
    HasDerivAt (fun t => ∏ i ∈ s, adjust (j i) t) (∑ i ∈ s, (j i)^2) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | @insert i s hi ih => simpa [hi] using (adjust_deriv (j i)).fun_mul ih

lemma rPath_deriv (n : ℕ) (r : ℝ) (j : ι → ℝ) :
    HasDerivAt (rPath n r j) (r*(total (squares j) / ((n:ℝ)+1))) 0 := by
  have hv : (∏ i, adjust (j i) 0) = 1 := by simp
  have h := ((adjust_prod_deriv j univ).rpow_const (p:=(((n+1:ℕ):ℝ)⁻¹))
    (Or.inl (by rw [hv]; norm_num))).const_mul r
  rw [hv,one_rpow,mul_one] at h
  rw [show ((n:ℝ)+1) = ((n+1:ℕ):ℝ) by push_cast; rfl, div_eq_mul_inv]
  exact h

lemma lambda_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    HasDerivAt (lambdaPath n r j) (1/r^2) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).div ((rPath_deriv n r j).fun_pow 2) (by
    simp [hr.ne'])
  convert h using 1
  · rfl
  simp
  field_simp

lemma fixed_charges (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      0 < rPath n r j t ∧
      (∀ i, 0 < 1-t*(y (j i) t)^2 ∧ charge (y (j i) t) t = j i) ∧
      adsArea n (rPath n r j t) (fun i => y (j i) t) t = area n r (factor (squares j)) := by
  have hr' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < rPath n r j t :=
    (rPath_deriv n r j).continuousAt.eventually (lt_mem_nhds (by simpa using hr))
  filter_upwards [hr',eventually_all.mpr (fun i => charge_eventually (j i))] with t ht h
  refine ⟨ht,fun i => ⟨(h i).1,(h i).2.1⟩,?_⟩
  have hc : ∀ i, 0 < cell (y (j i) t) t := fun i => div_pos (by positivity) (h i).1
  have ha : ∀ i, 0 < adjust (j i) t := by
    intro i
    unfold adjust
    rw [← (h i).2.2]
    exact div_pos (by positivity) (hc i)
  unfold adsArea rPath root area
  rw [mul_pow, rpow_inv_natCast_pow (prod_pos (fun i _ => ha i)).le (by omega),
    mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold adjust
  rw [← (h i).2.2,div_mul_cancel₀ _ (hc i).ne']
  rfl

end MP.Adiabatic
