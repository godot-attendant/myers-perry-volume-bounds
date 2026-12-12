module

public import MP.Classification
public import MP.Horizon
public import MP.Means

/-!
# Redistributing a fixed total of squared, dimensionless spins

There are k+1 independent rotation planes, indexed by Option (Fin k).
D = 2k+3 (odd), or D = 2k+4 (even). All feasibility statements use T > 0.
-/
@[expose] public section

noncomputable section
namespace MP
open Finset Real Filter Topology

/-- One exceptional value of 1+x and k identical others. -/
def splitSpin (k : ℕ) (a b : ℝ) : Option (Fin k) → ℝ
  | none => a-1
  | some _ => b-1

lemma split_nonneg (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ i, 0 ≤ splitSpin k a b i := by
  intro i
  cases i <;> simp [splitSpin,ha,hb]

lemma split_total (k : ℕ) (a b : ℝ) :
    total (splitSpin k a b) = a+k*b-((k:ℝ)+1) := by
  simp [total,Fintype.sum_option,splitSpin]
  ring

lemma split_factor (k : ℕ) (a b : ℝ) :
    factor (splitSpin k a b) = a*b^k := by
  simp [factor,Fintype.prod_option,splitSpin,show ∀ z : ℝ, 1+(z-1) = z by intro z; ring]

lemma heat_recip {ι : Type*} [Fintype ι] (n : ℕ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    heat n x = n - 2*(Fintype.card ι : ℝ) + 2 * ∑ i, (1+x i)⁻¹ := by
  have he : ∀ i, x i/(1+x i) = 1-(1+x i)⁻¹ := by
    intro i
    have hi := hx i
    field_simp
    ring
  unfold heat
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma split_heat (n k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    heat n (splitSpin k a b) = n - 2*((k:ℝ)+1) + 2 * (a⁻¹ + k/b) := by
  rw [heat_recip n (split_nonneg k ha hb)]
  simp [Fintype.sum_option,splitSpin,show ∀ z : ℝ, 1+(z-1) = z by intro z; ring,div_eq_mul_inv]

def Allowed {k : ℕ} (n : ℕ) (s : ℝ) (x : Option (Fin k) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ total x = s ∧ 0 < heat n x

def CanPass (n k : ℕ) (s : ℝ) : Prop :=
  ∃ x : Option (Fin k) → ℝ, Allowed n s x ∧ TV n (factor x) s

def CanFail (n k : ℕ) (s : ℝ) : Prop :=
  ∃ x : Option (Fin k) → ℝ, Allowed n s x ∧ ¬ TV n (factor x) s

theorem Allowed.outer {n k : ℕ} {s : ℝ} {x : Option (Fin k) → ℝ}
    (h : Allowed n s x) : Outer n x := outer_of_heat h.1 h.2.2

theorem single_allowed {n : ℕ} (k : ℕ) (hn : 3 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    Allowed n s (splitSpin k (1+s) 1) := by
  have h : 1 ≤ 1+s := by linarith
  refine ⟨split_nonneg k h le_rfl, by rw [split_total]; ring, ?_⟩
  rw [split_heat n k h le_rfl,div_one]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith [show (0:ℝ) < (1+s)⁻¹ by positivity]

theorem canFail_iff {n : ℕ} (k : ℕ) (hn : 3 ≤ n) {c s : ℝ} (hc : IsCut n c)
    (hs : 0 ≤ s) : CanFail n k s ↔ c < s := by
  constructor
  · rintro ⟨x,hx,hv⟩
    exact lt_of_not_ge fun he => hv
      ((hc.sharp_total (Option (Fin k)) hs).mpr he x hx.1 hx.2.1)
  · intro h
    refine ⟨_,single_allowed k hn hs,?_⟩
    rw [split_factor,one_pow,mul_one,hc.criterion hs]
    exact h.not_ge

/-- In odd dimensions a non-extremal passing split exists for every nonnegative total. -/
theorem odd_pass {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    CanPass (2*k) k s := by
  have hk' : 0 < (k:ℝ) := by positivity
  let b : ℝ := 1+s/k
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : 0 < b := by linarith
  refine ⟨splitSpin k 1 b,⟨split_nonneg k le_rfl hb,?_,?_⟩,?_⟩
  · rw [split_total]
    unfold b
    field_simp
    ring
  · rw [split_heat (2*k) k le_rfl hb,inv_one]
    push_cast
    linarith [div_pos hk' hb']
  · unfold TV
    rw [split_factor,one_mul, mul_comm 2 k, pow_mul, mul_comm k 2]
    have h : boost (2*k) s ≤ b := by
      unfold b boost
      push_cast
      exact add_le_add_right (div_le_div_of_nonneg_left hs hk' (by linarith)) _
    exact pow_le_pow_left₀ (pow_pos (boost_pos _ hs) _).le
      (pow_le_pow_left₀ (boost_pos _ hs).le h _) _

/-- Uniform upper bound at the positive-temperature side of the extremal surface
for D = 2k+4. The omitted point itself has zero temperature. -/
theorem even_product_lt {k : ℕ} {a b s : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (he : a⁻¹+k/b = 1/2) (hs : s = a+k*b-((k:ℝ)+1)) {x : Option (Fin k) → ℝ}
    (hx : Allowed (2*k+1) s x) : factor x < a*b^k := by
  obtain ⟨hn,ht,hT⟩ := hx
  rw [heat_recip _ hn,Fintype.card_option,Fintype.card_fin] at hT
  push_cast at hT
  apply Means.product_upper (by simp) (by linarith : 0 < a) hab
    (fun i => by linarith [hn i] : ∀ i, 0 < 1+x i)
  · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
      nsmul_eq_mul,show ∑ i, x i = s from ht]
    push_cast
    linarith
  · linarith

/-- Move a tiny amount from the small axis to the k large ones. This raises
the reciprocal sum, keeps the total fixed and approaches the supremum. -/
lemma split_approach {k : ℕ} (hk : 1 ≤ k) {a b L : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hL : L < a*b^k) :
    ∃ t : ℝ, 0 < t ∧ 1 < a-k*t ∧ L < (a-k*t)*(b+t)^k ∧
      a⁻¹+k/b < (a-k*t)⁻¹ + k/(b+t) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 1 < a-k*t :=
    (show ContinuousAt (fun t : ℝ => a-k*t) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using ha))
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), L < (a-k*t)*(b+t)^k :=
    (show ContinuousAt (fun t : ℝ => (a-k*t)*(b+t)^k) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hL))
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hat,hlt⟩ := (h3.and ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,hat,hlt,?_⟩
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hp : 0 < a-k*t := by linarith
  have hden : a*(a-k*t) < b*(b+t) := by
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hab
      (by nlinarith [mul_pos hk' ht]) hp.le hbp
  have hh := div_lt_div_of_pos_left (mul_pos hk' ht) (mul_pos hap hp) hden
  have h4 : (a-k*t)⁻¹-a⁻¹ = k*t/(a*(a-k*t)) := by field_simp; ring
  have h5 : k/b-k/(b+t) = k*t/(b*(b+t)) := by field_simp; ring
  linarith

theorem even_pass_iff {k : ℕ} (hk : 1 ≤ k) {a b s : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (he : a⁻¹+k/b = 1/2)
    (hs : s = a+k*b-((k:ℝ)+1)) :
    CanPass (2*k+1) k s ↔ boost (2*k+1) s ^ (2*k+1) < (a*b^k)^2 := by
  constructor
  · rintro ⟨x,hx,hv⟩
    exact lt_of_le_of_lt hv (pow_lt_pow_left₀ (even_product_lt ha hab he hs hx)
      (factor_pos hx.1).le (by decide : (2:ℕ) ≠ 0))
  · intro h
    have hbp : 0 < b := by linarith
    have hap : 0 < a := by linarith
    obtain ⟨L,hL,hlt⟩ := exists_between h
    have hs0 : 0 ≤ s := by nlinarith [show (0:ℝ) ≤ k by positivity]
    have hLpos := (pow_pos (boost_pos _ hs0) _).trans hL
    have hsqrt : √L < a*b^k := (Real.sqrt_lt (by positivity) (by positivity)).mpr hlt
    obtain ⟨t,ht,hat,hlt',hrec⟩ := split_approach hk ha hab hsqrt
    have hbt : 1 ≤ b+t := by linarith
    refine ⟨splitSpin k (a-k*t) (b+t), ⟨split_nonneg k hat.le hbt, ?_, ?_⟩, ?_⟩
    · rw [split_total,hs]
      ring
    · rw [split_heat _ _ hat.le hbt]
      push_cast
      linarith
    · unfold TV
      rw [split_factor]
      have hp := pow_lt_pow_left₀ hlt' (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
      rw [sq_sqrt hLpos.le] at hp
      exact (hL.trans hp).le

end MP
