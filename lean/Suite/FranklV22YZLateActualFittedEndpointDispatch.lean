import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZLateActualFittedEndpointDispatch
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitWindowEndpoint
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateActualBivariateRateCenter (F actual_two_rate_value_eq)
open FranklV22YZLateOuterPairBoxes (twoAtoms atomicSite atom_expansion_exact bend)

theorem actual_fitted_rate_between {x y q w : ℝ} (X : x∈Ioc (0:ℝ) 1)
    (Y : y∈Ioc (0:ℝ) 1) (Q : q∈Ioc (0:ℝ) 1) (xy : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    q∈Icc x y := by
  have E := actual_A0_strict_closed.antitoneOn X Y xy
  have Hy : A0 y≤A0 q := by
    rw [←Fit]
    nlinarith only [mul_nonneg W.1 (sub_nonneg.mpr E)]
  have Hx : A0 q≤A0 x := by
    rw [←Fit]
    nlinarith only [mul_nonneg (sub_nonneg.mpr W.2) (sub_nonneg.mpr E)]
  exact ⟨le_of_not_gt (fun h=>(not_lt_of_ge Hx) (actual_A0_strict_closed Q X h)),
    le_of_not_gt (fun h=>(not_lt_of_ge Hy) (actual_A0_strict_closed Y Q h))⟩

theorem actual_twoAtoms_single_rate_eq (a γ m k τ δ β η e x w : ℝ) :
    twoAtoms a γ m k τ δ β η e x x w =
      γ*(k-τ^2)-e-η+atomicSite a γ m k τ δ β η x := by
  rw [atom_expansion_exact]
  unfold bend
  ring

/-- Original paid score across a continuous stripe, from its two
clipped numerical endpoint certificates and genuine singleton
checks. No weight division is used when the rates coincide. -/
theorem actual_fitted_twoAtoms_from_stripe_edges
    {a γ m k τ δ β η e x y q ql qh w L : ℝ}
    (A : 0≤a) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (QL : ql∈Ioc (0:ℝ) 1) (QH : qh∈Ioc (0:ℝ) 1)
    (xy : x≤y) (Q : q∈Icc ql qh) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (Lo : ql∈Icc x y → L<twoAtoms a γ m k τ δ β η e x y (weight (A0 ql) x y))
    (Hi : qh∈Icc x y → L<twoAtoms a γ m k τ δ β η e x y (weight (A0 qh) x y))
    (SX : x∈Icc ql qh → L<twoAtoms a γ m k τ δ β η e x x w)
    (SY : y∈Icc ql qh → L<twoAtoms a γ m k τ δ β η e y y w) :
    L<twoAtoms a γ m k τ δ β η e x y w := by
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨QL.1.trans_le Q.1,Q.2.trans QH.2⟩
  have R := actual_fitted_rate_between X Y Q0 xy W Fit
  rcases lt_or_eq_of_le xy with H|E
  · have D := ne_of_gt (actual_A0_strict_closed X Y H)
    let c := γ*(k-τ^2)-e-η
    let s := atomicSite a γ m k τ δ β η
    have J (t : ℝ) : twoAtoms a γ m k τ δ β η e x y (weight (A0 t) x y)=F a (A0 t) c s x y := by
      rw [atom_expansion_exact]
      rfl
    rw [actual_two_rate_value_eq D Fit]
    exact original_fit_window_endpoint_or_singleton A X Y H QL QH Q R
      (fun hx => (J ql) ▸ Lo hx) (fun hy => (J qh) ▸ Hi hy)
      (fun hx => (actual_twoAtoms_single_rate_eq _ _ _ _ _ _ _ _ _ x w) ▸ SX hx)
      (fun hy => (actual_twoAtoms_single_rate_eq _ _ _ _ _ _ _ _ _ y w) ▸ SY hy)
  · subst y
    have Eq : q=x := le_antisymm R.2 R.1
    exact SX (Eq ▸ Q)

#print axioms actual_fitted_rate_between
#print axioms actual_fitted_twoAtoms_from_stripe_edges
end FranklV22YZLateActualFittedEndpointDispatch
