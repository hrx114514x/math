import Suite.FranklV22YZLateHighEdgeLogParam

namespace FranklV22YZLateHighSubintervalFace
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateActualHighEdgeConstrained (constrainedSite constrained_site_eq_original actual_bend_grouped_high_edge_derivative)
open FranklV22YZLateActualHighEdgeMonotone (highExpr leadCoeff boundedRest)
open FranklV22YZLateOuterPairBoxes (atomicSite bend)

theorem actual_high_subinterval_min_at_upper {α γ mass k τ δ β η x q e u y : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Q : q∈Ioc (0:ℝ) 1) (M : 0<mass)
    (xe : x≤q) (qe : q≤e) (e0 : 0.09≤e) (u1 : u<1) (Y : y∈Icc e u)
    (dl : ∀ z∈Icc e u,A0 (z*z)≤k) (DD : ∀ z∈Icc e u,0<A0 x-A0 z)
    (D0 : 0≤δ) (R : 0≤τ^2-δ*0.09/mass^2)
    (F : ∀ z∈Ioo e u,
      0≤leadCoeff α γ mass k τ β η x (A0 q) (atomicSite α γ mass k τ δ β η x) z ∧
      leadCoeff α γ mass k τ β η x (A0 q) (atomicSite α γ mass k τ δ β η x) z*log (1-e)+
        boundedRest α γ mass k τ β η x (A0 q) z≤0) :
    bend (atomicSite α γ mass k τ δ β η x) (atomicSite α γ mass k τ δ β η u)
        (α*gap x u) (weight (A0 q) x u)≤
      bend (atomicSite α γ mass k τ δ β η x) (atomicSite α γ mass k τ δ β η y)
        (α*gap x y) (weight (A0 q) x y) := by
  let Fx := atomicSite α γ mass k τ δ β η x
  let f := highExpr α γ mass k τ β η x (A0 q) Fx
  have A {z : ℝ} (Z : z∈Icc e u) : z∈Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<0.09).trans_le (e0.trans Z.1),Z.2.trans_lt u1⟩
  have H {z : ℝ} (Z : z∈Icc e u) : HasDerivAt f
      ((1-weight (A0 q) x z)*(leadCoeff α γ mass k τ β η x (A0 q) Fx z*log (1-z)+
        boundedRest α γ mass k τ β η x (A0 q) z)) z :=
    actual_bend_grouped_high_edge_derivative X (A Z) M (sub_ne_zero.mp (DD z Z).ne')
  have U : AntitoneOn f (Icc e u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc e u)
    · intro z Z
      exact (H Z).continuousAt.continuousWithinAt
    · intro z Z
      rw [interior_Icc] at Z
      exact (H ⟨Z.1.le,Z.2.le⟩).differentiableAt.differentiableWithinAt
    · intro z Z
      rw [interior_Icc] at Z
      let Z' : z∈Icc e u := ⟨Z.1.le,Z.2.le⟩
      rw [(H Z').deriv]
      have W : weight (A0 q) x z≤1 := by
        apply (div_le_one (DD z Z')).2
        exact sub_le_sub_right (A0_antitone_closed X Q xe) _
      have L := log_le_log (sub_pos.mpr (A Z').2) (sub_le_sub_left Z.1.le 1)
      have J := mul_le_mul_of_nonneg_left L (F z Z).1
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr W)
        ((add_le_add_right J _).trans (F z Z).2)
  have O : u∈Icc e u := ⟨Y.1.trans Y.2,le_rfl⟩
  have H0 := U Y O Y.2
  have E (z : ℝ) (Z : z∈Icc e u) :
      atomicSite α γ mass k τ δ β η z=constrainedSite α γ mass k τ β η z :=
    constrained_site_eq_original M (e0.trans Z.1) (dl z Z) D0 R
  rw [E u O,E y Y]
  exact H0

end FranklV22YZLateHighSubintervalFace
#print axioms FranklV22YZLateHighSubintervalFace.actual_high_subinterval_min_at_upper
