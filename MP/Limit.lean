module

public import MP.Endpoints

/-!
# The lower edge at vanishing radius

The limiting radius zero is never a member of the state space. The norm
threshold for approaching it is inclusive in odd dimensions.
-/
@[expose] public section

noncomputable section
namespace MP.Spectrum
open Real Finset Physical Filter Topology

def NearZero (n k : ℕ) (μ Q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, Fits n k μ Q r ∧ r < ε

lemma near_event {n k : ℕ} {μ Q : ℝ} (ha : NearZero n k μ Q)
    {f : ℝ → Prop} (hf : ∀ᶠ r in 𝓝 (0:ℝ), f r) :
    ∃ r, Fits n k μ Q r ∧ f r := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨r,hr,he⟩ := ha ε hε
  exact ⟨r,hr,hb (by rwa [Real.dist_eq,sub_zero,abs_of_pos hr.1])⟩

lemma nonzero_norm {n k : ℕ} (hn : 3 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ¬ NearZero n k μ 0 := by
  intro ha
  have h : ∀ᶠ r in 𝓝 (0:ℝ), r^n < μ :=
    (show ContinuousAt (fun r : ℝ => r^n) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa [zero_pow (by omega : n ≠ 0)]))
  obtain ⟨r,⟨hr,x,hx,hp⟩,he⟩ := near_event ha h
  have hu : factor x ≤ boost k (total x)^(k+1) := reverse_isoperimetric (by simp) hx.1
  rw [hx.2.1,hp,zero_div,boost,zero_div,add_zero,one_pow,div_le_iff₀ (by positivity),one_mul] at hu
  exact he.not_ge hu

/-- An explicit upper bound on the mass at sufficiently small radius. -/
def tail (n k : ℕ) (Q r : ℝ) :=
  let N := (k:ℝ)+1
  let h := offset n k
  ((1+(k:ℝ)*N^2*r^2/(h*Q))/h) * ((Q+N*r^2)/(k:ℝ))^k * r^(n-2*k)

lemma tail_bound {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {μ Q r : ℝ} (hQ : 0 < Q) (hf : Fits n k μ Q r)
    (he : 0 ≤ excess n k (Q/r^2)) :
    μ < tail n k Q r := by
  have hk : 1 ≤ k := by omega
  have hk' : 0 < (k:ℝ) := by positivity
  have hr := hf.1
  have hs : 0 ≤ Q/r^2 := by positivity
  let s := Q/r^2
  let N := (k:ℝ)+1
  let h := offset n k
  let a := small n k s
  let b := big n k s
  let v := stretch n k s
  have hN : 0 < N := by unfold N; positivity
  have hh : 0 < h := (offset_bounds hd).1
  have hv : 1 ≤ v := (stretch_eq hk he).1
  have hvp := zero_lt_one.trans_le hv
  obtain ⟨ha,hab,hS,_⟩ := edge_data hd hk he
  have htest := ((product_iff hd hk hs _).mp hf.2).2
  rw [ite_eq_right (not_lt.mpr he)] at htest
  have hb : 0 < b := zero_lt_one.trans (ha.trans_le hab)
  have hs1 : s ≤ N*b := by unfold N b s; linarith
  have hs2 : h*b ≤ N*v := by
    change h*(((k:ℝ)+v)/h) ≤ N*v
    rw [mul_div_cancel₀ _ hh.ne']
    unfold N
    nlinarith
  have hs3 : h*s ≤ N^2*v := calc
    h*s ≤ h*(N*b) := mul_le_mul_of_nonneg_left hs1 hh.le
    _ = N*(h*b) := by ring
    _ ≤ N*(N*v) := mul_le_mul_of_nonneg_left hs2 hN.le
    _ = N^2*v := by ring
  have h4 : (k:ℝ)/v ≤ (k:ℝ)*N^2*r^2/(h*Q) := by
    unfold s at hs3
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hs3
    rw [div_le_div_iff₀ hvp (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hs3 hk'.le]
  have hbnd : a ≤ (1+(k:ℝ)*N^2*r^2/(h*Q))/h := by
    have haeq : a = (1+(k:ℝ)/v)/h := by
      change (((k:ℝ)+v)/h)/v = _
      field_simp
      ring
    rw [haeq]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  have hbnd' : b*r^2 ≤ (Q+N*r^2)/(k:ℝ) := by
    have he' : (k:ℝ)*b ≤ Q/r^2+N := by unfold b N; linarith
    rw [le_div_iff₀ hk']
    field_simp at he'
    linarith
  rw [div_lt_iff₀ (by positivity)] at htest
  have hde : (r^2)^k*r^(n-2*k) = r^n := by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le (by omega : 2*k ≤ n)]
  refine htest.trans_le ?_
  calc
    a*b^k*r^n = a*(b*r^2)^k*r^(n-2*k) := by rw [← hde,mul_pow b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hbnd (pow_le_pow_left₀ (by positivity) hbnd' k)
        (by positivity) (by positivity)) (by positivity)

lemma near_necessary {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) (ha : NearZero n k μ Q) :
    n = 2*k ∧ μ ≤ (Q/(k:ℝ))^k := by
  have hQ' : 0 < Q := hQ.lt_of_ne (by
    intro he
    exact nonzero_norm hn hμ (he.symm ▸ ha))
  have hh := (offset_bounds hd).1
  have hu : μ ≤ tail n k Q 0 := by
    by_contra! h
    have h1 : ∀ᶠ r in 𝓝 (0:ℝ), tail n k Q r < μ :=
      (show ContinuousAt (tail n k Q) 0 by unfold tail; fun_prop).eventually (gt_mem_nhds h)
    have h2 : ∀ᶠ r in 𝓝 (0:ℝ),
        0 < offset n k * (Q+((k:ℝ)+1)*r^2) - ((k:ℝ)+1)^2*r^2 :=
      (show ContinuousAt (fun r : ℝ =>
        offset n k * (Q+((k:ℝ)+1)*r^2) - ((k:ℝ)+1)^2*r^2) 0 by fun_prop).eventually
        (lt_mem_nhds (by simpa using mul_pos hh hQ'))
    obtain ⟨r,hf,hb,he⟩ := near_event ha (h1.and h2)
    have hr := hf.1
    have ht : 0 ≤ excess n k (Q/r^2) := by
      unfold excess
      field_simp
      linarith
    exact hb.not_ge (tail_bound hn hd hQ' hf ht).le
  rcases hd with rfl|rfl
  · refine ⟨rfl,?_⟩
    have h : offset (2*k) k = 1 := by unfold offset; push_cast; ring
    simpa [tail,h] using hu
  · have he : 2*k+1-2*k = 1 := by omega
    simp [tail,he] at hu
    linarith

/-- A single zero spin and k equal spins supply a sufficiently large product.
Concentration then gives the exact mass at the chosen radius. -/
lemma odd_fit {k : ℕ} (hk : 2 ≤ k) {μ Q r : ℝ} (hQ : 0 ≤ Q) (hr : 0 < r)
    (hl : axisMass (2*k) Q r ≤ μ) (hu : μ ≤ (Q/(k:ℝ))^k) :
    Fits (2*k) k μ Q r := by
  have hk' : 0 < (k:ℝ) := by positivity
  let b := 1+Q/r^2/(k:ℝ)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have ha : Allowed (2*k) (Q/r^2) (splitSpin k 1 b) := by
    refine ⟨split_nonneg _ le_rfl hb,?_,?_⟩
    · rw [split_total]
      unfold b
      field_simp
      ring
    · rw [split_heat _ _ le_rfl hb,inv_one]
      push_cast
      linarith [div_pos hk' hb']
  rw [axisMass_formula (by omega : 3 ≤ 2*k) Q hr,← le_div_iff₀ (by positivity)] at hl
  refine ⟨hr,interpolate (by positivity) ha hl ?_⟩
  rw [split_factor,one_mul,div_le_iff₀ (by positivity),pow_mul,← mul_pow]
  apply hu.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold b
  field_simp
  nlinarith

theorem near_zero_iff {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1)
    {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    NearZero n k μ Q ↔ n = 2*k ∧ μ ≤ (Q/(k:ℝ))^k := by
  refine ⟨near_necessary hn hd hμ hQ,?_⟩
  rintro ⟨rfl,h⟩ ε hε
  obtain ⟨R,hR,he,_⟩ := greatest_radius k hn hμ hQ
  let r := min R (ε/2)
  have hr : 0 < r := lt_min hR (by positivity)
  have hl := ((axisMass_mono hn hQ).monotoneOn hr.le hR.le (min_le_left R (ε/2))).trans he.le
  exact ⟨r,odd_fit (by omega) hQ hr hl h,(min_le_right R (ε/2)).trans_lt (by linarith)⟩

end MP.Spectrum
