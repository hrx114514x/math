import Suite.FranklV22YZLateActualBivariateRateCenter

namespace FranklV22YZLateActualFitWindowEndpoint
open Real Set
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateOuterPairBoxes (bend blend_endpoint_sound)
open FranklV22YZLateActualBivariateRateCenter (F)

private theorem actual_A0_strict_open : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun a ha=>(A0_derivative a ha).continuousAt.continuousWithinAt
  · intro a ha
    have ha' := interior_subset ha
    rw [(A0_derivative a ha').deriv]
    exact div_neg_of_neg_of_pos (log_neg (sub_pos.mpr ha'.2) (by linarith only [ha'.1])) (pow_pos ha'.1 _)

theorem actual_A0_strict_closed : StrictAntiOn A0 (Set.Ioc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hy.2 with hlt|h1
  · exact actual_A0_strict_open ⟨hx.1,hxy.trans hlt⟩ ⟨hy.1,hlt⟩ hxy
  · subst y
    have E : A0 (1:ℝ)=0 := by unfold A0; rw [bitEntropy_eq_bin,binEntropy_one,zero_div]
    rw [E]
    unfold A0
    rw [bitEntropy_eq_bin]
    exact div_pos (binEntropy_pos hx.1 hxy) hx.1

theorem fitted_stripe_endpoint_floor {a base x y q ql qh L : ℝ} {s : ℝ→ℝ}
    (A : 0≤a) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) (xy : x<y)
    (QL : ql∈Ioc (0:ℝ) 1) (QH : qh∈Ioc (0:ℝ) 1)
    (Q : q∈Icc ql qh)
    (S : L<F a (A0 ql) base s x y) (T : L<F a (A0 qh) base s x y) :
    L<F a (A0 q) base s x y := by
  have hsep := sub_pos.mpr (actual_A0_strict_closed X Y xy)
  have qI : q∈Ioc (0:ℝ) 1 := ⟨QL.1.trans_le Q.1,Q.2.trans QH.2⟩
  have W : weight (A0 q) x y∈Icc (weight (A0 qh) x y) (weight (A0 ql) x y) := by
    constructor
    · exact div_le_div_of_nonneg_right
        (sub_le_sub_right (actual_A0_strict_closed.antitoneOn qI QH Q.2) _) hsep.le
    · exact div_le_div_of_nonneg_right
        (sub_le_sub_right (actual_A0_strict_closed.antitoneOn QL qI Q.1) _) hsep.le
  have R : 0≤a*gap x y := mul_nonneg A
    ((div_nonneg (sq_nonneg (x-y)) (by norm_num)).trans (S29_mixed_kernel_gap X Y))
  have J := (add_le_add_left (blend_endpoint_sound (f:=s x) (g:=s y) R W) base)
  unfold F at S T ⊢
  have G : L-base<min (bend (s x) (s y) (a*gap x y) (weight (A0 qh) x y))
    (bend (s x) (s y) (a*gap x y) (weight (A0 ql) x y)) :=
    lt_min (by linarith only [T]) (by linarith only [S])
  linarith only [J,G]

theorem original_fit_window_endpoint_or_singleton {a base x y q ql qh L : ℝ} {s : ℝ→ℝ}
    (A : 0≤a) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) (xy : x<y)
    (QL : ql∈Ioc (0:ℝ) 1) (QH : qh∈Ioc (0:ℝ) 1)
    (Q : q∈Icc ql qh) (XY : q∈Icc x y)
    (Ll : ql∈Icc x y → L<F a (A0 ql) base s x y)
    (Lh : qh∈Icc x y → L<F a (A0 qh) base s x y)
    (LX : x∈Icc ql qh → L<base+s x)
    (LY : y∈Icc ql qh → L<base+s y) :
    L<F a (A0 q) base s x y := by
  have loI : max ql x∈Ioc (0:ℝ) 1 :=
    ⟨QL.1.trans_le (le_max_left _ _),max_le QL.2 X.2⟩
  have hiI : min qh y∈Ioc (0:ℝ) 1 :=
    ⟨lt_min QH.1 Y.1,(min_le_left _ _).trans QH.2⟩
  have Dx : A0 x≠A0 y := ne_of_gt (actual_A0_strict_closed X Y xy)
  have Lp : L<F a (A0 (max ql x)) base s x y := by
    by_cases B : x≤ql
    · rw [max_eq_left B]
      exact Ll ⟨B,Q.1.trans XY.2⟩
    · have H : ql≤x := le_of_not_ge B
      rw [max_eq_right H]
      unfold F weight
      rw [div_self (sub_ne_zero.mpr Dx)]
      simpa [bend] using LX ⟨H,XY.1.trans Q.2⟩
  have Hp : L<F a (A0 (min qh y)) base s x y := by
    by_cases B : qh≤y
    · rw [min_eq_left B]
      exact Lh ⟨XY.1.trans Q.2,B⟩
    · have H : y≤qh := le_of_not_ge B
      rw [min_eq_right H]
      unfold F weight
      rw [sub_self,zero_div]
      simpa [bend] using LY ⟨Q.1.trans XY.2,H⟩
  exact fitted_stripe_endpoint_floor A X Y xy loI hiI
    ⟨max_le Q.1 XY.1,le_min Q.2 XY.2⟩ Lp Hp

end FranklV22YZLateActualFitWindowEndpoint
#print axioms FranklV22YZLateActualFitWindowEndpoint.original_fit_window_endpoint_or_singleton
