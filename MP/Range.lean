module

public import MP.Redistribute

/-!
# An exact product test in both parities

The inputs are the total s and a candidate product p. The output consists entirely
of elementary inequalities, with one square root in the extremal branch.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset

def offset (n k : ℕ) : ℝ := (k:ℝ)+1-(n:ℝ)/2
def excess (n k : ℕ) (s : ℝ) := offset n k * (s + (k:ℝ)+1) - ((k:ℝ)+1)^2

def stretch (n k : ℕ) (s : ℝ) :=
  let d := excess n k s / (2*(k:ℝ))
  1+d+√(d*(2+d))

def big (n k : ℕ) (s : ℝ) := ((k:ℝ)+stretch n k s) / offset n k
def small (n k : ℕ) (s : ℝ) := big n k s / stretch n k s

/-- At zero excess the upper endpoint is already excluded. -/
def Test (n k : ℕ) (s p : ℝ) : Prop :=
  1+s ≤ p ∧
    if excess n k s < 0 then p ≤ boost k s ^ (k+1)
    else p < small n k s * big n k s ^ k

lemma offset_bounds {n k : ℕ} (hd : n = 2*k ∨ n = 2*k+1) :
    0 < offset n k ∧ offset n k ≤ 1 := by
  unfold offset
  rcases hd with rfl|rfl <;> push_cast <;> constructor <;> linarith

lemma stretch_eq {n k : ℕ} (hk : 1 ≤ k) {s : ℝ} (he : 0 ≤ excess n k s) :
    1 ≤ stretch n k s ∧ (k:ℝ) * (stretch n k s - 1)^2 = excess n k s * stretch n k s := by
  let d := excess n k s / (2*(k:ℝ))
  have hk' : 0 < (k:ℝ) := by positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : 2*(k:ℝ)*d = excess n k s := by unfold d; field_simp
  have hs := sq_sqrt (by positivity : 0 ≤ d*(2+d))
  change 1 ≤ 1+d+√(d*(2+d)) ∧ (k:ℝ) * (1+d+√(d*(2+d)) - 1)^2 =
    excess n k s * (1+d+√(d*(2+d)))
  refine ⟨by linarith [sqrt_nonneg (d*(2+d))],?_⟩
  rw [← hd']
  linarith [congrArg (fun t : ℝ => (k:ℝ)*t) hs]

lemma edge_data {n k : ℕ} (hd : n = 2*k ∨ n = 2*k+1) (hk : 1 ≤ k)
    {s : ℝ} (he : 0 ≤ excess n k s) :
    let a := small n k s
    let b := big n k s
    1 < a ∧ a ≤ b ∧ s = a+k*b-((k:ℝ)+1) ∧ a⁻¹+k/b = offset n k := by
  intro a b
  obtain ⟨hh,hu⟩ := offset_bounds hd
  obtain ⟨hv,hs⟩ := stretch_eq hk he
  have hv' := zero_lt_one.trans_le hv
  have hk' : 0 < (k:ℝ) := by positivity
  have hb : 0 < b := by unfold b big; positivity
  have ha : 1 < a := by
    unfold a small big
    rw [lt_div_iff₀ hv',lt_div_iff₀ hh]
    nlinarith
  refine ⟨ha,?_,?_,?_⟩
  · exact div_le_self hb.le hv
  · unfold a b small big
    unfold excess at hs
    field_simp
    linarith
  · unfold a b small big
    field_simp
    ring

lemma balanced {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (he : excess n k s < 0) :
    Allowed n s (splitSpin k (boost k s) (boost k s)) := by
  let b := boost k s
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hb
  have hu : offset n k * b < (k:ℝ)+1 := by
    have hp' : 0 < (k:ℝ)+1 := by positivity
    unfold excess at he
    unfold b boost
    field_simp
    linarith
  refine ⟨split_nonneg _ hb hb,?_,?_⟩
  · rw [split_total]
    unfold boost
    field_simp
    ring
  · rw [split_heat n k hb hb]
    unfold offset at hu
    field_simp
    linarith

lemma interpolate {n k : ℕ} {s p : ℝ} {x : Option (Fin k) → ℝ}
    (hs : 0 ≤ s) (ha : Allowed n s x) (hl : 1+s ≤ p) (hu : p ≤ factor x) :
    ∃ y : Option (Fin k) → ℝ, Allowed n s y ∧ factor y = p := by
  have hp : 0 < p := by linarith
  obtain ⟨y,hy,he⟩ := ha.between
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1+s) hl 2) (pow_le_pow_left₀ hp.le hu 2)
  exact ⟨y,hy,(pow_left_inj₀ (factor_pos hy.1).le hp.le (by decide : (2:ℕ) ≠ 0)).mp he⟩

theorem product_iff {n k : ℕ} (hd : n = 2*k ∨ n = 2*k+1) (hk : 1 ≤ k)
    {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
    (∃ x : Option (Fin k) → ℝ, Allowed n s x ∧ factor x = p) ↔ Test n k s p := by
  unfold Test
  constructor
  · rintro ⟨x,⟨hx,ht,hT⟩,rfl⟩
    refine ⟨by rw [← ht]; exact one_add_total_le_factor hx,?_⟩
    split
    · rw [← ht]
      exact reverse_isoperimetric (n:=k) (by simp) hx
    · rename_i he
      obtain ⟨ha,hab,hS,hR⟩ := edge_data hd hk (not_lt.mp he)
      rw [heat_recip _ hx,Fintype.card_option,Fintype.card_fin] at hT
      push_cast at hT
      apply Means.product_upper (by simp) (zero_lt_one.trans ha) hab
        (fun i => by linarith [hx i] : ∀ i, 0 < 1+x i)
      · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
          nsmul_eq_mul,show ∑ i, x i = s from ht]
        push_cast
        linarith
      · unfold offset at hR
        linarith
  · rintro ⟨hl,hp⟩
    split at hp
    · rename_i he
      apply interpolate hs (balanced hs he) hl
      rw [split_factor,mul_comm,← pow_succ]
      exact hp
    · rename_i he
      obtain ⟨ha,hab,hS,hR⟩ := edge_data hd hk (not_lt.mp he)
      obtain ⟨t,ht,hat,hprod,hrec⟩ := split_approach hk ha hab hp
      have hb : 1 ≤ big n k s + t := by linarith
      apply interpolate hs (x:=splitSpin k (small n k s-k*t) (big n k s+t)) _ hl
      · rw [split_factor]
        exact hprod.le
      · refine ⟨split_nonneg _ hat.le hb,?_,?_⟩
        · rw [split_total]
          linarith
        · rw [split_heat _ _ hat.le hb]
          unfold offset at hR
          linarith

end MP.Spectrum
