import Suite.FranklV22YZLateS30HighEntropyRatio
import Suite.FranklV22YZLateActualHighEdgeConstrained
import Suite.FranklS31SmallRateTail

namespace FranklV22YZLateS30HighEndpointRatioTransfer
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklS31SmallRateTail (A0_nonneg)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateOuterPairBoxes (twoAtoms atomicSite)
open FranklV22YZLateActualHighEdgeConstrained (constrainedSite constrained_site_eq_original)
open FranklV22YZLateS30HighEntropyRatio (high_A0_square_ratio)
open FranklV22YZLateS30HighEndpointAlgebra (gap fitted_high_endpoint_diff)

private theorem A01 : A0 (1:ℝ)=0 := by
  simp [A0,FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]

theorem constrained_high_increase {α γ m k τ δ β η y : ℝ}
    (M : 0<m) (Y : y∈Ioc (0:ℝ) 1) (Yd : 0.09≤y)
    (G : 0≤γ) (K : 0≤k) (E : 0≤η)
    (Yk : A0 (y*y)≤k) (D0 : 0≤δ) (Rad : 0≤τ^2-δ*0.09/m^2) :
    (α+γ*y/m)*A0 (y*y)-β*A0 y ≤
      atomicSite α γ m k τ δ β η y-atomicSite α γ m k τ δ β η 1 := by
  have K1 : A0 ((1:ℝ)*1)≤k := by simpa only [one_mul,A01] using K
  rw [constrained_site_eq_original M Yd Yk D0 Rad,
      constrained_site_eq_original M (by norm_num : (0.09:ℝ)≤1) K1 D0 Rad]
  have E1 : 1≤1/y := (le_div_iff₀ Y.1).2 (by simpa only [one_mul] using Y.2)
  have m1 : m≤m/y := by
    have h := mul_le_mul_of_nonneg_left E1 M.le
    simpa only [mul_one,div_eq_mul_inv,one_mul] using h
  have T := mul_nonneg (div_nonneg (mul_nonneg G K) M.le) (sub_nonneg.mpr Y.2)
  unfold constrainedSite
  rw [one_mul,A01]
  simp only [one_mul,sub_zero,div_one,mul_zero,sub_self,zero_add,zero_sub]
  calc
    _ ≤ (α+γ*y/m)*A0 (y*y)-β*A0 y+
        (γ*k/m)*(1-y)+(γ*τ^2+η)*(m/y-m) := by
      have W := mul_nonneg (show 0≤γ*τ^2+η by positivity) (sub_nonneg.mpr m1)
      linarith only [T,W]
    _ = _ := by ring

/-- True one-sided transfer from the fitted endpoint at y=1, with no log
derivative singularity. The remaining comparison is an algebraic inequality
in bounded quantities, rather than an assumed numerical endpoint. -/
theorem actual_high_pair_ge_true_endpoint {α γ m k τ δ β η e x y q w : ℝ}
    (M : 0<m) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Icc (0.999:ℝ) 1)
    (A : 0≤α) (G : 0≤γ) (K : 0≤k) (E : 0≤η)
    (Yk : A0 (y*y)≤k) (D0 : 0≤δ) (Rad : 0≤τ^2-δ*0.09/m^2)
    (AX : 0<A0 x) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (balance : β + (atomicSite α γ m k τ δ β η x-atomicSite α γ m k τ δ β η 1+
      α*(1-w-A0 q/A0 x)*gap x 1)/A0 x ≤ 1.82*(α*(1-w)+γ*y/m)) :
    twoAtoms α γ m k τ δ β η e x 1 (A0 q/A0 x)≤
      twoAtoms α γ m k τ δ β η e x y w := by
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.999).trans_le Y.1,Y.2⟩
  have xy : x*y∈Ioc (0:ℝ) 1 :=
    ⟨mul_pos X.1 Y0.1, (mul_le_of_le_one_right X.1.le Y.2).trans X.2⟩
  have AM := A0_antitone_closed xy X (mul_le_of_le_one_right X.1.le Y.2)
  have gapBound : -A0 (y*y)≤gap x y-gap x 1 := by
    unfold gap
    rw [mul_one,mul_one,A01]
    linarith only [AM]
  have F := constrained_high_increase (α:=α) (τ:=τ) (β:=β) M Y0
    ((by norm_num : (0.09:ℝ)≤0.999).trans Y.1) G K E Yk D0 Rad
  have W1 : 0≤1-w := sub_nonneg.mpr W.2
  have AB : 0≤α*w*(1-w) := mul_nonneg (mul_nonneg A W.1) W1
  have L := mul_le_mul_of_nonneg_left F W1
  have H := mul_le_mul_of_nonneg_left gapBound AB
  have C0 : 0≤α*(1-w)+γ*y/m := add_nonneg (mul_nonneg A W1)
    (div_nonneg (mul_nonneg G Y0.1.le) M.le)
  have S := mul_le_mul_of_nonneg_left (high_A0_square_ratio Y.1 Y.2) C0
  have T := mul_le_mul_of_nonneg_right balance (A0_nonneg Y0)
  have U : 0≤ (α*(1-w)+γ*y/m)*A0 (y*y) -
      A0 y*(β + (atomicSite α γ m k τ δ β η x-atomicSite α γ m k τ δ β η 1+
      α*(1-w-A0 q/A0 x)*gap x 1)/A0 x) := by
    calc
      0≤ (α*(1-w)+γ*y/m)*(1.82*A0 y) -
          (β + (atomicSite α γ m k τ δ β η x-atomicSite α γ m k τ δ β η 1+
            α*(1-w-A0 q/A0 x)*gap x 1)/A0 x)*A0 y := by
        rw [← mul_assoc, mul_comm (α*(1-w)+γ*y/m) (1.82:ℝ)]
        exact sub_nonneg.mpr T
      _ ≤ _ := by rw [mul_comm (A0 y)]; exact sub_le_sub_right S _
  have V := mul_nonneg W1 U
  apply sub_nonneg.mp
  rw [fitted_high_endpoint_diff (α:=α) (γ:=γ) (m:=m) (k:=k) (τ:=τ)
      (δ:=δ) (β:=β) (η:=η) (e:=e) AX FIT]
  linear_combination L+H+V

end FranklV22YZLateS30HighEndpointRatioTransfer
#print axioms FranklV22YZLateS30HighEndpointRatioTransfer.actual_high_pair_ge_true_endpoint
