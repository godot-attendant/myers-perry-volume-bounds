module

public import MP.Charges
public import MP.Volume

/-!
# Sign classification in mass and the squared angular momentum norm

The thermodynamic volume in the statement is a fixed-charge pressure
derivative. The physical inputs are the standard Kerr–AdS charges, the
Myers–Perry horizon and heat laws, and direct area-entropy proportionality.
-/
@[expose] public section

noncomputable section
namespace MP.Physical
open Finset Real Filter Topology Adiabatic Angular

def reducedMass (n : ℕ) (ω M : ℝ) := 16*π*M/(((n:ℝ)+1)*ω)
def index (n : ℕ) (ω M Jsq : ℝ) :=
  ((((n:ℝ)+1)/(2*M))^2 * Jsq) / (root n (reducedMass n ω M))^2

/-- Compare the mass length on the left with the volume length on the right. -/
def relation (o : Ordering) (l r : ℝ) : Prop :=
  match o with
  | .lt => l < r
  | .eq => l = r
  | .gt => r < l

def Response {ι : Type*} [Fintype ι] (n : ℕ) (ω r : ℝ) (j : ι → ℝ) (V : ℝ) : Prop :=
  (∀ᶠ t in 𝓝 (0:ℝ),
    0 < rPath n r j t ∧
    (∀ i, 0 < 1-t*(y (j i) t)^2 ∧ charge (y (j i) t) t = j i) ∧
    adsArea n (rPath n r j t) (fun i => y (j i) t) t = area n r (factor (squares j))) ∧
  Tendsto (fun t => (physicalMass n ω r j t - physicalMass n ω r j 0) /
    (pressure n r j t - pressure n r j 0)) (𝓝[≠] (0:ℝ)) (𝓝 V)

/-- Existence over actual radii and signed dimensional rotation parameters.
Jsq is the sum of the squared MP angular momenta. All Jᵢ are held separately
constant along the pressure variation of each chosen black hole. -/
def Attains (n k : ℕ) (ω M Jsq : ℝ) (o : Ordering) : Prop :=
  ∃ (r : ℝ) (a : Option (Fin k) → ℝ) (V : ℝ),
    let j := fun i => a i / r
    0 < r ∧ Outer n (squares j) ∧ 0 < heat n (squares j) / (4*π*r) ∧
    physicalMass n ω r j 0 = M ∧ (∑ i, (momentum n M (a i))^2) = Jsq ∧
    Response n ω r j V ∧
    relation o (root n (reducedMass n ω M)) (root (n+2) (((n:ℝ)+2)*V/ω))

lemma radius_order (o : Ordering) {n : ℕ} {r p s : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp : 0 < p) (hs : 0 ≤ s) :
    relation o (massRadius n r p) (volumeRadius n r p s) ↔
      relation o (p^2) (boost n s ^ n) := by
  have h1 := volume_le_mass_iff hn hr hp hs
  unfold TV at h1
  have h2 : massRadius n r p ≤ volumeRadius n r p s ↔ p^2 ≤ boost n s ^ n := by
    have hb := boost_pos n hs
    unfold volumeRadius massRadius volume mass
    rw [root_le_iff (by positivity) (by positivity) hn.ne' (by omega),
      mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm (n+2) n,
      pow_add p n 2,← mul_assoc]
    exact mul_le_mul_iff_right₀ (by positivity)
  cases o with
  | lt => exact not_le.symm.trans ((not_congr h1).trans not_le)
  | gt => exact not_le.symm.trans ((not_congr h2).trans not_le)
  | eq => exact ⟨fun he => le_antisymm (h2.mp (le_of_eq he)) (h1.mp (ge_of_eq he)),
      fun he => le_antisymm (h2.mpr (le_of_eq he)) (h1.mpr (ge_of_eq he))⟩

lemma reduced_mass_iff {ι : Type*} [Fintype ι] (n : ℕ) {ω r : ℝ}
    (hω : 0 < ω) (hr : 0 < r) (M : ℝ) (j : ι → ℝ) :
    physicalMass n ω r j 0 = M ↔ mass n r (factor (squares j)) = reducedMass n ω M := by
  rw [physicalMass,mass_path_initial n hr]
  unfold reducedMass
  rw [eq_div_iff (by positivity)]
  field_simp

lemma norm_iff {ι : Type*} [Fintype ι] (n : ℕ) {ω M : ℝ}
    (hω : 0 < ω) (hM : 0 < M) (Jsq : ℝ) (a : ι → ℝ) :
    (∑ i, (momentum n M (a i))^2) = Jsq ↔
      (∑ i, (a i)^2) = index n ω M Jsq * (root n (reducedMass n ω M))^2 := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  have hl : 0 < root n (reducedMass n ω M) := rpow_pos_of_pos hμ _
  rw [index,div_mul_cancel₀ _ (by positivity), ← angular_norm n hM a]
  exact (mul_right_inj' (by positivity)).symm

lemma response_iff {ι : Type*} [Fintype ι] (n : ℕ) (ω : ℝ) {r : ℝ} (hr : 0 < r)
    (j : ι → ℝ) (V : ℝ) :
    Response n ω r j V ↔
      V = ω / ((n:ℝ)+2) * volume n r (factor (squares j)) (total (squares j)) := by
  have h := thermodynamic_volume n ω hr j
  exact ⟨fun hv => tendsto_nhds_unique hv.2 h,fun he => ⟨fixed_charges n hr j,he.symm ▸ h⟩⟩

theorem attainable_iff {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {ω M Jsq : ℝ}
    (hω : 0 < ω) (hM : 0 < M) (hJ : 0 ≤ Jsq) (o : Ordering) :
    Attains n k ω M Jsq o ↔
      ∃ (s : ℝ) (x : Option (Fin k) → ℝ),
      Allowed n s x ∧ Angular.fixed n s (factor x) (index n ω M Jsq) ∧
      relation o (factor x ^ 2) (boost n s ^ n) := by
  have hμ : 0 < reducedMass n ω M := by unfold reducedMass; positivity
  have hw : 0 ≤ index n ω M Jsq := by unfold index; positivity
  have hv : ∀ z : ℝ, ((n:ℝ)+2) * (ω/((n:ℝ)+2)*z) / ω = z := by
    intro z
    field_simp
  constructor
  · rintro ⟨r,a,V,hr,ho,ht,hm,hj,hV,hrel⟩
    let j := fun i => a i / r
    let x := squares j
    have hh := (reduced_mass_iff n hω hr M j).mp hm
    have hx : ∀ i, 0 ≤ x i := squares_nonneg j
    have hs := total_nonneg hx
    have hp := factor_pos hx
    have hv' := volume_le_mass_iff hn hr hp hs
    unfold massRadius at hv'
    rw [hh] at hv'
    have ha := (fixed_iff_realized hn hk hμ hw x).mpr
      ⟨r,a,hr,fun _ => rfl,rfl,ho,ht,hh,(norm_iff n hω hM Jsq a).mp hj,hv'⟩
    refine ⟨_,x,ha.1,ha.2,(radius_order o hn hr hp hs).mp ?_⟩
    rw [(response_iff n ω hr j V).mp hV,hv] at hrel
    rw [massRadius,hh]
    exact hrel
  · rintro ⟨s,x,ha,hf,hrel⟩
    obtain ⟨r,a,hr,hs,he,ho,ht,hm,hj,_⟩ :=
      (fixed_iff_realized hn hk hμ hw x).mp ⟨ha,hf⟩
    let j := fun i => a i / r
    have hx : squares j = x := funext hs
    have hm' : mass n r (factor (squares j)) = reducedMass n ω M := by rwa [hx]
    let V := ω/((n:ℝ)+2) * volume n r (factor (squares j)) (total (squares j))
    refine ⟨r,a,V,hr,?_,?_,(reduced_mass_iff n hω hr M j).mpr hm',
      (norm_iff n hω hM Jsq a).mpr hj,(response_iff n ω hr j V).mpr rfl,?_⟩
    · change Outer n (squares j)
      rwa [hx]
    · change 0 < heat n (squares j) / (4*π*r)
      rwa [hx]
    · have h := (radius_order o hn hr (factor_pos ha.1) (he ▸ total_nonneg ha.1 : 0 ≤ s)).mpr hrel
      rw [massRadius,hm] at h
      unfold V
      rw [hv,hx,he]
      exact h

/-- All signs for any positive mass and any prescribed squared spin norm.
Here n=D−3 and k+1 is the number of independent rotation planes. -/
theorem classification {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1) :
    ∃ c u : ℝ, IsCut n c ∧ upper n k u ∧ 0 < band n c ∧ band n c < u ∧
      ∀ ω M Jsq : ℝ, 0 < ω → 0 < M → 0 ≤ Jsq →
        let w := index n ω M Jsq
        (Attains n k ω M Jsq .lt ↔ band n c < w) ∧
        (Attains n k ω M Jsq .gt ↔ 0 < w ∧ w < u) ∧
        (Attains n k ω M Jsq .eq ↔ w = 0 ∨ (band n c ≤ w ∧ w < u)) := by
  obtain ⟨c,u,hc,hu,hb,hl,h⟩ := Angular.classification hn hd
  refine ⟨c,u,hc,hu,hb,hl,?_⟩
  intro ω M Jsq hω hM hJ w
  have hw : 0 ≤ w := by unfold w index; positivity
  have hh := h w hw
  have he := attainable_iff (n:=n) (k:=k) (by omega) (by omega) hω hM hJ
  refine ⟨(he .lt).trans ?_,(he .gt).trans hh.2.1,(he .eq).trans hh.2.2⟩
  simpa only [Fail,TV,not_le,relation,w] using hh.1

end MP.Physical
