module

public import MP.Redistribute

/-! The distinction between strict improvement and saturation at fixed total. -/
@[expose] public section

noncomputable section
namespace MP
open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι]

lemma heat_continuous {u : ℝ → ι → ℝ} {a : ℝ} (n : ℕ)
    (hc : ∀ i, ContinuousAt (fun t => u t i) a) (hx : ∀ i, 0 ≤ u a i) :
    ContinuousAt (fun t => heat n (u t)) a := by
  have hf : ∀ i, ContinuousAt (fun t => u t i / (1+u t i)) a := by
    intro i
    exact (hc i).div (continuousAt_const.add (hc i)) (by dsimp; linarith [hx i])
  have h : ∀ s : Finset ι, ContinuousAt (fun t => ∑ i ∈ s, u t i / (1+u t i)) a := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (hf i).add ih
  exact continuousAt_const.sub (continuousAt_const.mul (h univ))

def mix (x y : ι → ℝ) (t : ℝ) (i : ι) := (1-t)*x i + t*y i

lemma gain_mix {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : factor x < factor y) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    factor x < factor (mix x y t) := by
  have ha : ∀ i, 0 < 1+x i := fun i => by linarith [hx i]
  have hb : ∀ i, 0 < 1+y i := fun i => by linarith [hy i]
  have h1 := factor_pos hx
  have h2 := rpow_lt_rpow h1.le h ht
  have hem : factor x ^ (1-t) * factor x ^ t = factor x := by
    rw [← rpow_add h1,sub_add_cancel,rpow_one]
  calc
    factor x = factor x ^ (1-t) * factor x ^ t := hem.symm
    _ < factor x ^ (1-t) * factor y ^ t :=
      mul_lt_mul_of_pos_left h2 (rpow_pos_of_pos h1 _)
    _ ≤ _ := by
      unfold factor
      rw [← finsetProd_rpow _ _ (fun i _ => (ha i).le),
          ← finsetProd_rpow _ _ (fun i _ => (hb i).le), ← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => mul_nonneg (rpow_pos_of_pos (ha i) _).le
        (rpow_pos_of_pos (hb i) _).le) ?_
      intro i _
      have hh := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht.le
        (ha i).le (hb i).le (sub_add_cancel _ _)
      unfold mix
      linarith

/-- For physical dimensions n < 2(k+1), k+1 < n+1 and nonzero total,
any passing state can be replaced by a strictly passing one.
The equal split is used for interpolation only; it need not itself have positive T. -/
theorem strict_total {n k : ℕ} (hk : k < n) (hd : n ≤ (k+1)*2)
    {s : ℝ} (hs : 0 < s) (h : CanPass n k s) :
    ∃ x : Option (Fin k) → ℝ, Allowed n s x ∧ boost n s ^ n < factor x ^ 2 := by
  obtain ⟨x,hx,hv⟩ := h
  rcases lt_or_eq_of_le (show boost n s ^ n ≤ factor x ^ 2 from hv) with ht|ht
  · exact ⟨x,hx,ht⟩
  let z := s/((k:ℝ)+1)
  let y : Option (Fin k) → ℝ := fun _ => z
  have hz : 0 < z := by unfold z; positivity
  have hy : ∀ i, 0 ≤ y i := fun _ => hz.le
  have hy' : total y = s := by
    simp [total,y,z]
    field_simp
  have he : factor x < factor y := by
    have he' : factor y = (1+z)^(k+1) := by simp [factor,y]
    have hb : boost n s < 1+z := by
      have hkn : (k:ℝ) < n := by exact_mod_cast hk
      exact add_lt_add_right (div_lt_div_of_pos_left hs (by positivity) (by linarith)) _
    apply lt_of_pow_lt_pow_left₀ 2 (factor_pos hy).le
    rw [← ht,he',← pow_mul]
    exact (pow_lt_pow_left₀ hb (boost_pos _ hs.le).le (by omega : n ≠ 0)).trans_le
      (pow_le_pow_right₀ (by linarith) hd)
  have he0 : mix x y 0 = x := by ext i; simp [mix]
  have hc : ContinuousAt (fun t => heat n (mix x y t)) 0 :=
    heat_continuous (u:=mix x y) n (fun i => by unfold mix; fun_prop) (he0.symm ▸ hx.1)
  have ht' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < heat n (mix x y t) :=
    hc.eventually (lt_mem_nhds (by simpa only [he0] using hx.2.2))
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,hu,hw⟩ :=
    (hnear.and (((eventually_lt_nhds zero_lt_one).and ht').filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨mix x y t,⟨?_,?_,hw⟩,ht.trans_lt (pow_lt_pow_left₀
    (gain_mix hx.1 hy he hp hu.le) (factor_pos hx.1).le (by decide : (2:ℕ) ≠ 0))⟩
  · exact fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (hx.1 i))
      (mul_nonneg hp.le (hy i))
  · have hh := hx.2.1
    unfold total at *
    rw [show (∑ i, mix x y t i) = (1-t)*(∑ i, x i)+t*(∑ i, y i) by
          simp only [mix,sum_add_distrib,← mul_sum],hh,hy']
    ring

end MP
