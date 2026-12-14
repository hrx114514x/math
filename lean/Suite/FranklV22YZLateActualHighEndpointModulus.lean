import Suite.FranklV22YZLateEndpointModulus

namespace FranklV22YZLateActualHighEndpointModulus
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualHighEdgeMonotone (highExpr leadCoeff boundedRest)
open FranklV22YZLateActualHighEdgeConstrained
open FranklV22YZLateOuterPairBoxes (atomicSite bend)
open FranklV22YZLateEndpointModulus (primitive modulus_lower_at_one)

private theorem A0cont (x : ℝ) (h : x≠0) : ContinuousAt A0 x := by
  unfold A0 FranklV10MaskedConstants.bitEntropy
  have G := FranklV10Coupling.entropyTerm_continuous
  exact ((G.add (G.comp (continuous_const.sub continuous_id))).continuousAt).div continuousAt_id h

theorem actual_high_original_with_endpoint_loss {α γ mass k τ δ β η x q e y ℓ r : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Q : q∈Ioc (0:ℝ) 1) (M : 0<mass)
    (xe : x≤q) (qe : q≤e) (e0 : 0.09≤e) (Y : y∈Icc e 1)
    (dl : ∀ z∈Icc e 1,A0 (z*z)≤k) (DD : ∀ z∈Icc e 1,0<A0 x-A0 z)
    (D0 : 0≤δ) (R : 0≤τ^2-δ*0.09/mass^2)
    (L0 : 0≤ℓ) (R0 : 0≤r)
    (F : ∀ z∈Ioo e 1,
      -ℓ≤leadCoeff α γ mass k τ β η x (A0 q) (atomicSite α γ mass k τ δ β η x) z ∧
        boundedRest α γ mass k τ β η x (A0 q) z≤r) :
    bend (atomicSite α γ mass k τ δ β η x) (atomicSite α γ mass k τ δ β η 1)
        (α*gap x 1) (weight (A0 q) x 1)-ℓ*primitive y-r*(1-y)≤
      bend (atomicSite α γ mass k τ δ β η x) (atomicSite α γ mass k τ δ β η y)
        (α*gap x y) (weight (A0 q) x y) := by
  let Fx := atomicSite α γ mass k τ δ β η x
  let f := highExpr α γ mass k τ β η x (A0 q) Fx
  have A {z : ℝ} (Z : z∈Icc e 1) : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [e0,Z.1],Z.2⟩
  have H {z : ℝ} (Z : z∈Ioo e 1) : HasDerivAt f
      ((1-weight (A0 q) x z)*(leadCoeff α γ mass k τ β η x (A0 q) Fx z*log (1-z)+
        boundedRest α γ mass k τ β η x (A0 q) z)) z := by
    have T : z∈Ioo (0:ℝ) 1 := ⟨(A ⟨Z.1.le,Z.2.le⟩).1,Z.2⟩
    exact actual_bend_grouped_high_edge_derivative X T M (sub_ne_zero.mp (DD z ⟨Z.1.le,Z.2.le⟩).ne')
  have C : ContinuousOn f (Icc e 1) := by
      intro z Z
      have NZ := (A Z).1.ne'
      have W : ContinuousAt (fun t=>weight (A0 q) x t) z :=
        (continuousAt_const.sub (A0cont z NZ)).div
          (continuousAt_const.sub (A0cont z NZ)) (DD z Z).ne'
      have axz : ContinuousAt (fun t=>A0 (x*t)) z :=
        (A0cont (x*z) (mul_ne_zero X.1.ne' NZ)).comp
          (continuousAt_const.mul continuousAt_id)
      have azz : ContinuousAt (fun t=>A0 (t*t)) z := by
        have sq : ContinuousAt (fun t : ℝ=>t*t) z := continuousAt_id.mul continuousAt_id
        simpa only [Function.comp_apply] using (A0cont (z*z) (mul_ne_zero NZ NZ)).comp (f:=fun t:ℝ=>t*t) sq
      have G : ContinuousAt (fun t=>α*gap x t) z := continuousAt_const.mul
        (((continuousAt_const.mul axz).sub continuousAt_const).sub azz)
      have S : ContinuousAt (constrainedSite α γ mass k τ β η) z := by
        unfold constrainedSite
        exact (((continuousAt_const.mul azz).add (continuousAt_const.mul
          (((continuousAt_id.div_const mass).mul (azz.sub continuousAt_const)).add
            (continuousAt_const.div continuousAt_id NZ)))).sub
          (continuousAt_const.mul (A0cont z NZ))).add (continuousAt_const.div continuousAt_id NZ)
      exact (((W.mul continuousAt_const).add ((continuousAt_const.sub W).mul S)).add
        (((W.mul (continuousAt_const.sub W)).mul G))).continuousWithinAt
  have MVT (z : ℝ) (Z : z∈Ioo e 1) :
      ∃ d, HasDerivAt f d z ∧ d≤ -ℓ*log (1-z)+r := by
    have Zc : z∈Icc e 1 := ⟨Z.1.le,Z.2.le⟩
    have D := DD z Zc
    have Zu := A Zc
    let w := weight (A0 q) x z
    have W1 : w≤1 := by
      apply (div_le_one D).2
      exact sub_le_sub_right (A0_antitone_closed X Q xe) _
    have W0 : 0≤w := by
      exact div_nonneg (sub_nonneg.mpr (A0_antitone_closed Q Zu (qe.trans Z.1.le))) D.le
    have L : log (1-z)≤0 := log_nonpos (sub_pos.mpr Z.2).le (by linarith [Zu.1])
    have B : 0≤ -ℓ*log (1-z)+r :=
      add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr L0) L) R0
    have K := add_le_add (mul_le_mul_of_nonpos_right (F z Z).1 L) (F z Z).2
    exact ⟨_,H Z,(mul_le_mul_of_nonneg_left K (sub_nonneg.mpr W1)).trans
      (mul_le_of_le_one_left B (by linarith [W0] : 1-w≤1))⟩
  have O : (1:ℝ)∈Icc e 1 := ⟨Y.1.trans Y.2,le_rfl⟩
  have H0 := modulus_lower_at_one O.1 Y C MVT
  have E (z : ℝ) (Z : z∈Icc e 1) :
      atomicSite α γ mass k τ δ β η z=constrainedSite α γ mass k τ β η z :=
    constrained_site_eq_original M (e0.trans Z.1) (dl z Z) D0 R
  rw [E 1 O,E y Y]
  exact H0


end FranklV22YZLateActualHighEndpointModulus
#print axioms FranklV22YZLateActualHighEndpointModulus.actual_high_original_with_endpoint_loss

