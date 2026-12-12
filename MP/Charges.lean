module

public import MP.Signs
public import MP.Twins

/-!
# Main classification theorem and its conserved-quantity interpretation

D = n+3. There are k+1 independent rotation planes.
c is the unique positive one-spin zero and u is the upper cutoff in w.
The sign predicates quantify separately over all admissible spin distributions.
-/
@[expose] public section

noncomputable section
namespace MP.Angular
open Finset Real

def upper (n k : ℕ) (u : ℝ) : Prop :=
  (n = 2*k ∧ u = (n:ℝ)+1) ∨
  (n = 2*k+1 ∧ ∃ v : ℝ, 1 < v ∧ Even.edge k v = 0 ∧ u = band n (Even.loadAt k v))

/-- All three possible signs at fixed mass and squared spin norm for D ≥ 6. -/
theorem classification {n k : ℕ} (hn : 3 ≤ n) (hd : n = 2*k ∨ n = 2*k+1) :
    ∃ c u : ℝ, IsCut n c ∧ upper n k u ∧ 0 < band n c ∧ band n c < u ∧
      ∀ w : ℝ, 0 ≤ w →
        (Fail n k w ↔ band n c < w) ∧
        (Strict n k w ↔ 0 < w ∧ w < u) ∧
        (Tight n k w ↔ w = 0 ∨ (band n c ≤ w ∧ w < u)) := by
  have cuts : ∃ c u : ℝ, IsCut n c ∧ upper n k u ∧ band n c < u ∧
      ∀ w : ℝ, 0 ≤ w → (Pass n k w ↔ w < u) := by
    rcases hd with rfl|rfl
    · obtain ⟨c,hc,h⟩ := odd_conserved (by omega : 2 ≤ k)
      exact ⟨c,_,hc,.inl ⟨rfl,rfl⟩,band_limit _ ((turn_pos hn).trans hc.beyond).le,
        fun _ hw => (h _ hw).2⟩
    · obtain ⟨c,v,hc,hv,he,hg,h⟩ := even_conserved (by omega : 1 ≤ k)
      have hp := (turn_pos hn).trans hc.beyond
      exact ⟨c,_,hc,.inr ⟨rfl,v,hv,he,rfl⟩,band_mono _ hp.le (hp.trans hg).le hg,
        fun _ hw => (h _ hw).2⟩
  obtain ⟨c,u,hc,hu,hl,h⟩ := cuts
  have hp := (turn_pos hn).trans hc.beyond
  have hb : 0 < band n c := div_pos hp (boost_pos n hp.le)
  refine ⟨c,u,hc,hu,hb,hl,fun w hw => ⟨fail_iff k hn hc hw,?_,?_⟩⟩
  · rw [strict_iff hn hd hw,h w hw,and_comm]
  · rw [tight_iff hn hd hc hw,h w hw]
    constructor
    · rintro ⟨hs,h0|hs'⟩
      · exact .inl h0
      · exact .inr ⟨hs',hs⟩
    · rintro (rfl|⟨hm,hv⟩)
      · exact ⟨hb.trans hl,.inl rfl⟩
      · exact ⟨hv,.inr hm⟩

/-- The MP angular momentum law, in units G=1. -/
def momentum (n : ℕ) (M a : ℝ) : ℝ := 2*M*a/((n:ℝ)+1)

lemma angular_norm {ι : Type*} [Fintype ι] (n : ℕ) {M : ℝ} (hM : 0 < M) (a : ι → ℝ) :
    (((n:ℝ)+1)/(2*M))^2 * (∑ i, (momentum n M (a i))^2) = ∑ i, (a i)^2 := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold momentum
  field_simp

/-- The admissibility and fixed-w equations encode exactly the realizable states at
a prescribed positive mass μ. The last equivalence uses the two physical radii. -/
theorem fixed_iff_realized {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {s w μ : ℝ}
    (hμ : 0 < μ) (hw : 0 ≤ w) (x : Option (Fin k) → ℝ) :
    (Allowed n s x ∧ fixed n s (factor x) w) ↔
    ∃ (r : ℝ) (a : Option (Fin k) → ℝ), 0 < r ∧
      (∀ i, spin r (a i) = x i) ∧ total x = s ∧ Outer n x ∧
      0 < heat n x / (4*π*r) ∧ mass n r (factor x) = μ ∧
      (∑ i, (a i)^2) = w * (root n μ)^2 ∧
      (volumeRadius n r (factor x) s ≤ root n μ ↔ TV n (factor x) s) := by
  constructor
  · rintro ⟨ha,hf⟩
    obtain ⟨r,a,hr,hx,ho,ht,hm,hj,hv⟩ := realize hn hk hμ hw ha hf
    exact ⟨r,a,hr,hx,ha.2.1,ho,ht,hm,hj,hv⟩
  · rintro ⟨r,a,hr,hx,hs,_,ht,hm,hj,_⟩
    have hnn : ∀ i, 0 ≤ x i := fun i => by rw [← hx i]; exact sq_nonneg _
    have ht' : 0 < heat n x := by
      rw [lt_div_iff₀ (by positivity),zero_mul] at ht
      exact ht
    refine ⟨⟨hnn,hs,ht'⟩,?_⟩
    have he := (spin_norm hr a).trans hj
    have hxa : spinVector r a = x := funext hx
    rw [hxa,hs] at he
    have he' := congrArg (fun z : ℝ => z^n) he
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2 n,pow_mul,pow_mul] at he'
    unfold root at he'
    rw [rpow_inv_natCast_pow hμ.le hn.ne',← hm,mass] at he'
    unfold fixed
    apply mul_left_cancel₀ (by positivity : (r^n)^2 ≠ 0)
    rw [he']
    ring

end MP.Angular
