import Suite.FranklV22YZEarlyOrientationPairMoments
namespace FranklV22YZEarlyOrientationFittedMoments
open Real Set
open scoped BigOperators
open FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyOrientationPairMoments
open FranklV22YZEarlyOrientationCoarse
theorem fitted_as_original_moments (q m ρ A c4 : ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q<1) (hρ : ρ=(1-m)/(1+m)) :
    let τ := actualT0 q m
    let d := actualD q m
    let b := q*q
    let C := polyConstant τ ρ d b
    let Q := quadraticCoef τ d b
    let J := linearCoef τ ρ d b
    A*orientationFitPay q m ρ-c4*(q-m)^2 =
      fixedMomentPart m A Q J C+orientMoment m ρ (A*d) (A*(Q-J)) (A*Q) c4 (m*q) (m*q^2) := by
  dsimp only
  let w : Bool→ℝ := fun a=>if a then m/q else 1-m/q
  let x : Bool→ℝ := fun a=>if a then q else 0
  have m0 : 0<m := by linarith
  have q0 : 0<q := m0.trans_le hmq
  have W : ∑ i,w i=1 := by simp [Fintype.sum_bool,w]
  have X : ∑ i,w i*x i=m := by simp [Fintype.sum_bool,w,x,hq, q0.ne']
  have X2 : ∑ i,w i*(x i)^2=m*q := by
    simp [Fintype.sum_bool,w,x]
    field_simp [q0.ne'] <;> ring
  have X3 : ∑ i,w i*(x i)^3=m*q^2 := by
    simp [Fintype.sum_bool,w,x]
    field_simp [q0.ne'] <;> ring
  have H := actual_orientation_polynomial_is_moments w x m ρ (actualT0 q m) (actualD q m)
    (q*q) A c4 W X m0 hρ
  dsimp only at H
  rw [X2,X3] at H
  have E : pairMean w (fun i k=>orientationPolyPay (actualT0 q m) ρ (actualD q m)
    (q*q) (x i*x k) (orientS ρ (x i) (x k)))=orientationFitPay q m ρ :=
    exact_original_fitted_orientation_law q m ρ hm hmq hq
  rw [E,show ((m*q-m^2)^2)/m^2=(q-m)^2 by field_simp [m0.ne']; ring] at H
  exact H

#print axioms fitted_as_original_moments
end FranklV22YZEarlyOrientationFittedMoments
