import Suite.FranklV22YZPhysicalParametricExtreme
import Suite.FranklV22YZFiniteTrueGate
import Suite.FranklV22YZStrongActualGuard
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZEndpointSharpActual
open FranklV22YZExteriorPrices
open scoped BigOperators

theorem actual_low_exterior_payment_weighted_on_two_extreme_bands {I C : Type*} [Fintype I] [Fintype C]
    (w x : I→ℝ) (v : C→I→ℝ) (a p : C→ℝ) (P M : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1) (hv : ∀ k i,0≤v k i)
    (hV : ∀ k,∑ i,v k i=1)
    (hMix : ∀ i,∑ k,a k*v k i=w i) (hP : (∑ k,a k*p k)≤P)
    (hTest : ∀ k i,(gAbove (v k) x (x i))^2+
       (gBelow (v k) x (x i))^2/(1-aAbove (v k) x (x i))≤p k)
    (hEmpty : ∀ k,(gAbove (v k) x 2)^2+
       (gBelow (v k) x 2)^2/(1-aAbove (v k) x 2)≤p k)
    (hs : ∀ i, x i≤0.01 ∨ 0.89≤x i)
    (hMargin : ∀ p∈officialPackedRows,∀ y∈Icc (0:ℝ) 1,M<realPlane p y) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    M*(BE:ℝ)<
      2*(9.55+(sigma:ℝ)+(FranklV22YZExteriorPrices.a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*P-
      (9.55+(sigma:ℝ))*D+(FranklV22YZExteriorPrices.a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_low_exterior_payment_on_two_extreme_bands w x P M hw hW hx hm he
    (weighted_gate_of_finite_cell_tests w x v a p P ha hA hv hV hx hMix hP hTest hEmpty)
    hs hMargin
#print axioms actual_low_exterior_payment_weighted_on_two_extreme_bands
theorem actual_low_exterior_payment_weighted_strong_on_two_extreme_bands {I C : Type*} [Fintype I] [Fintype C]
    (w x : I→ℝ) (v : C→I→ℝ) (a p : C→ℝ) (P : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1) (hv : ∀ k i,0≤v k i)
    (hV : ∀ k,∑ i,v k i=1)
    (hMix : ∀ i,∑ k,a k*v k i=w i) (hP : (∑ k,a k*p k)≤P)
    (hTest : ∀ k i,(gAbove (v k) x (x i))^2+
       (gBelow (v k) x (x i))^2/(1-aAbove (v k) x (x i))≤p k)
    (hEmpty : ∀ k,(gAbove (v k) x 2)^2+
       (gBelow (v k) x 2)^2/(1-aAbove (v k) x 2)≤p k)
    (hs : ∀ i, x i≤0.01 ∨ 0.89≤x i) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    (0.000000452169:ℝ)*(BE:ℝ)<
      2*(9.55+(sigma:ℝ)+(FranklV22YZExteriorPrices.a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*P-
      (9.55+(sigma:ℝ))*D+(FranklV22YZExteriorPrices.a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_low_exterior_payment_weighted_on_two_extreme_bands w x v a p P
    0.000000452169 hw hW hx hm he ha hA hv hV hMix hP hTest hEmpty hs
    verified_strong_all_original_real
#print axioms actual_low_exterior_payment_weighted_strong_on_two_extreme_bands
end FranklV22YZActualSecondPlane
