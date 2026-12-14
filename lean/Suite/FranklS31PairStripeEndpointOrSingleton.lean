import Suite.FranklS31TwoRateWeight
import Suite.FranklS31ActualTileReduction

namespace FranklS31TwoRateWeight
open Set Finset Real
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklS31FeatureGram

private theorem strict_A0 : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun a ha=>(A0_derivative a ha).continuousAt.continuousWithinAt
  · intro a ha
    have ha' := interior_subset ha
    rw [(A0_derivative a ha').deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos ha'.1 _)
    exact log_neg (sub_pos.mpr ha'.2) (by linarith only [ha'.1])

private theorem strict_A0_closed_right : StrictAntiOn A0 (Set.Ioc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hy.2 with hlt|h1
  · exact strict_A0 ⟨hx.1,hxy.trans hlt⟩ ⟨hy.1,hlt⟩ hxy
  · subst y
    have E : A0 (1:ℝ)=0 := by
      unfold A0
      rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin,binEntropy_one,zero_div]
    rw [E]
    unfold A0
    rw [FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
    exact div_pos (binEntropy_pos hx.1 hxy) hx.1


noncomputable def twoRateWeight (q x y : ℝ) := (A0 q-A0 y)/(A0 x-A0 y)
noncomputable def rowPair (x y a β sx sy fc ξ q : ℝ) :=
  let w := twoRateWeight q x y
  a+β*A0 q+w*sx+(1-w)*sy+w*(1-w)*gram x y+
    reciprocalPoly s31HighN ξ (w*rateFeature x+(1-w)*rateFeature y-fc)
noncomputable def rowSingleton (x a β sx fc ξ : ℝ) :=
  a+β*A0 x+sx+reciprocalPoly s31HighN ξ (rateFeature x-fc)

theorem rowPair_left_singleton {x y a β sx sy fc ξ : ℝ} (hn : A0 x≠A0 y) :
    rowPair x y a β sx sy fc ξ x = rowSingleton x a β sx fc ξ := by
  unfold rowPair twoRateWeight rowSingleton
  rw [div_self (sub_ne_zero.mpr hn)]
  simp

theorem rowPair_right_singleton {x y a β sx sy fc ξ : ℝ} :
    rowPair x y a β sx sy fc ξ y = rowSingleton y a β sy fc ξ := by
  unfold rowPair twoRateWeight rowSingleton
  rw [sub_self,zero_div]
  simp

theorem pair_q_endpoint_floor {x y a β sx sy fc ξ q ql qh L : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1) (hxy : x<y)
    (hqL : ql∈Set.Ioc (0:ℝ) 1) (hqH : qh∈Set.Ioc (0:ℝ) 1)
    (hfit : q∈Set.Icc ql qh)
    (hL : L≤rowPair x y a β sx sy fc ξ ql)
    (hH : L≤rowPair x y a β sx sy fc ξ qh) : L≤rowPair x y a β sx sy fc ξ q := by
  let w := fun t => twoRateWeight t x y
  let C := a+β*A0 y+sy
  let B := β*(A0 x-A0 y)+sx-sy
  let F := fun w=>C+B*w+w*(1-w)*gram x y+
      reciprocalPoly s31HighN ξ (w*rateFeature x+(1-w)*rateFeature y-fc)
  have hden : A0 y<A0 x := strict_A0_closed_right hx hy hxy
  have heq (v : ℝ) : rowPair x y a β sx sy fc ξ v=F (w v) := by
    have e : w v*(A0 x-A0 y)=A0 v-A0 y := by
      unfold w twoRateWeight
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hden))
    unfold rowPair F C B
    change _ = _
    -- The equality is affine in A0(v); the remaining Gram and feature terms are unchanged.
    linear_combination -β*e
  rw [heq] at hL hH ⊢
  have qI : q∈Set.Ioc (0:ℝ) 1 := ⟨hqL.1.trans_le hfit.1,hfit.2.trans hqH.2⟩
  have R : w qh≤w q := div_le_div_of_nonneg_right
    (sub_le_sub_right (strict_A0_closed_right.antitoneOn qI hqH hfit.2) _) (sub_nonneg.mpr hden.le)
  have S : w q≤w ql := div_le_div_of_nonneg_right
    (sub_le_sub_right (strict_A0_closed_right.antitoneOn hqL qI hfit.1) _) (sub_nonneg.mpr hden.le)
  have hw : ∃ t∈Set.Icc (0:ℝ) 1,w q=t*w ql+(1-t)*w qh := by
    by_cases H : w ql=w qh
    · refine ⟨0,by norm_num [Set.mem_Icc],?_⟩
      simp only [zero_mul,zero_add,sub_zero,one_mul]
      linarith only [R,S,H]
    · have hpos : 0<w ql-w qh := sub_pos.mpr ((R.trans S).lt_of_ne fun e=>H e.symm)
      let t := (w q-w qh)/(w ql-w qh)
      refine ⟨t,⟨div_nonneg (sub_nonneg.mpr R) hpos.le,?_⟩,?_⟩
      · apply (div_le_iff₀ hpos).2
        linarith only [S]
      · dsimp [t]
        field_simp [hpos.ne']
        ring
  obtain ⟨t,ht,hwt⟩ := hw
  exact two_rate_endpoint_floor hx hy ht hwt hL hH

/-- Exact full-stripe geometric reduction. Tests at q endpoints
are used only when they lie in the two-rate admissible interval;
otherwise the new endpoint is the appropriate true singleton join. -/
theorem pair_stripe_endpoint_or_singleton
    {x y a β sx sy fc ξ q ql qh L : ℝ}
    (hx : x∈Set.Ioc (0:ℝ) 1) (hy : y∈Set.Ioc (0:ℝ) 1) (hxy : x<y)
    (hqL : ql∈Set.Ioc (0:ℝ) 1) (hqH : qh∈Set.Ioc (0:ℝ) 1)
    (hfit : q∈Set.Icc ql qh) (hbetween : q∈Set.Icc x y)
    (hL : ql∈Set.Icc x y → L≤rowPair x y a β sx sy fc ξ ql)
    (hH : qh∈Set.Icc x y → L≤rowPair x y a β sx sy fc ξ qh)
    (hxS : x∈Set.Icc ql qh → L≤rowSingleton x a β sx fc ξ)
    (hyS : y∈Set.Icc ql qh → L≤rowSingleton y a β sy fc ξ) :
    L≤rowPair x y a β sx sy fc ξ q := by
  have loI : max ql x∈Set.Ioc (0:ℝ) 1 :=
    ⟨hqL.1.trans_le (le_max_left _ _),max_le hqL.2 hx.2⟩
  have hiI : min qh y∈Set.Ioc (0:ℝ) 1 :=
    ⟨lt_min hqH.1 hy.1,(min_le_left _ _).trans hqH.2⟩
  have Lp : L≤rowPair x y a β sx sy fc ξ (max ql x) := by
    by_cases h : x≤ql
    · rw [max_eq_left h]
      exact hL ⟨h,hfit.1.trans hbetween.2⟩
    · have h' : ql≤x := le_of_not_ge h
      rw [max_eq_right h',rowPair_left_singleton (ne_of_gt (strict_A0_closed_right hx hy hxy))]
      exact hxS ⟨h',hbetween.1.trans hfit.2⟩
  have Hp : L≤rowPair x y a β sx sy fc ξ (min qh y) := by
    by_cases h : qh≤y
    · rw [min_eq_left h]
      exact hH ⟨hbetween.1.trans hfit.2,h⟩
    · have h' : y≤qh := le_of_not_ge h
      rw [min_eq_right h',rowPair_right_singleton]
      exact hyS ⟨hfit.1.trans hbetween.2,h'⟩
  exact pair_q_endpoint_floor hx hy hxy loI hiI
    ⟨max_le hfit.1 hbetween.1,le_min hfit.2 hbetween.2⟩ Lp Hp

end FranklS31TwoRateWeight
#print axioms FranklS31TwoRateWeight.pair_stripe_endpoint_or_singleton
