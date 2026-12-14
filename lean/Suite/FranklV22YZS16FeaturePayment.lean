import Suite.FranklV22YZS16GateFloor
import Suite.FranklV22YZLargeMeanSourcePayment
import Suite.FranklV22YZActualExteriorDebit
namespace FranklV22YZS16FeaturePayment
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open scoped BigOperators

theorem source_endpoint_integrated_affine {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hAffine : ∀ p q : ℝ, p∈Icc (0:ℝ) 1→q∈Icc (0:ℝ) 1→
      FranklV22YZExteriorGram.D p q≤0.1898*g p*g q+0.1259*Jsharp2 p q) :
    (debit w x-0.1898*actualWeightedOptimizer w x tr)/0.1259≤
      ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j) := by
  have B : (∑ i,w i*g (x i))^2≤actualWeightedOptimizer w x tr := by
    have P := original_weighted_gate w x tr hw hW hx 0
    simpa only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] using P
  have H : debit w x≤0.1898*(∑ i,w i*g (x i))^2+0.1259*(∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) := by
    rw [actual_debit_kernel]
    refine le_trans (sum_le_sum (fun i _=>sum_le_sum (fun j _=>
      mul_le_mul_of_nonneg_left (hAffine _ _ (hx i) (hx j)) (mul_nonneg (hw i) (hw j))))) ?_
    simp_rw [mul_add,sum_add_distrib]
    have E (i j : I) : w i*w j*(0.1898*g (x i)*g (x j))=
        0.1898*((w i*g (x i))*(w j*g (x j))) := by ring
    have F (i j : I) : w i*w j*(0.1259*Jsharp2 (x i) (x j))=
        0.1259*(w i*w j*Jsharp2 (x i) (x j)) := by ring
    simp_rw [E,F,←mul_sum,←sum_mul,←pow_two]
    rfl
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<0.1259)).2
  linarith only [H,B]
#print axioms source_endpoint_integrated_affine

theorem feature_paid_of_affine_and_debit (T m e P D J : ℝ)
    (hT : 9.55≤T) (hm : 0.61120≤m) (he : 0≤e) (hP : 0.001296≤P)
    (hD : D≤0.213*P) (hJ : (D-0.1898*P)/0.1259≤J) :
    (0.0000228:ℝ)<sourceSite T m e P D J := by
  have hP0 : 0≤P := (by norm_num : (0:ℝ)≤0.001296).trans hP
  have MT := sourceSite_monotone_T 9.55 T m e P D J 0.213 hT hm he hP0 hD (by norm_num [gamma])
  refine lt_of_lt_of_le ?_ MT
  have E := mul_le_mul_of_nonneg_left hD (by norm_num [BE,sigma,a,gamma] : (0:ℝ)≤(BE:ℝ))
  have JA : ((a:ℝ)/0.1259)*(D-0.1898*P)≤(a:ℝ)*J := by
    have Q := mul_le_mul_of_nonneg_left hJ (by norm_num [a] : (0:ℝ)≤(a:ℝ))
    convert Q using 1 <;> ring
  have G : 0≤2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e := by
    exact mul_nonneg (mul_nonneg (by norm_num [sigma,a,gamma]) (sub_nonneg.mpr hm)) he
  have Z : 0.0176*P≤sourceSite 9.55 m e P D J := by
    unfold sourceSite
    norm_num [BE,sigma,a,gamma] at E JA G ⊢
    linarith only [E,JA,G,hP0]
  linarith only [Z,hP]
#print axioms feature_paid_of_affine_and_debit
end FranklV22YZS16FeaturePayment


namespace FranklV22YZS16FeaturePayment
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZS16GateFloor
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open scoped BigOperators

theorem actual_feature_source_payment_from_checked {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61120≤WAvg w x) (he : 0.09≤WAvg w (fun i=>h (x i)))
    (hAff : ∀ p q : ℝ, p∈Icc (0:ℝ) 1→q∈Icc (0:ℝ) 1→
      FranklV22YZExteriorGram.D p q≤0.1898*g p*g q+0.1259*Jsharp2 p q)
    (hDebit : debit w x≤0.213*actualWeightedOptimizer w x tr) :
    (0.0000228:ℝ)<sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) := by
  exact feature_paid_of_affine_and_debit _ _ _ _ _ _ hT hm (by linarith only [he])
    (actual_gate_floor_from_entropy w x tr hw hW hx he) hDebit
    (source_endpoint_integrated_affine w x tr hw hW hx hAff)
#print axioms actual_feature_source_payment_from_checked

theorem actual_high_source_payment_from_checked {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T mFloor omega c : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hFloor : 0.61120≤mFloor) (hm : mFloor≤WAvg w x) (hω : omega≤(gamma:ℝ))
    (hAff : ∀ p q : ℝ, p∈Icc (0:ℝ) 1→q∈Icc (0:ℝ) 1→
      FranklV22YZExteriorGram.D p q≤0.1898*g p*g q+0.1259*Jsharp2 p q)
    (hDebit : debit w x≤omega*actualWeightedOptimizer w x tr)
    (hC : c≤(9.55+(sigma:ℝ)+(a:ℝ))*(mFloor-0.61120)+(GE:ℝ)-(BE:ℝ)*omega) :
    c*actualWeightedOptimizer w x tr≤sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) := by
  let P := actualWeightedOptimizer w x tr
  let D := debit w x
  let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
  let m := WAvg w x
  let e := WAvg w (fun i=>h (x i))
  have P0 : 0≤P := actualOptimizer_nonneg w x tr hw hW hx
  have PE : P≤2*e := actualWeightedOptimizer_two_entropy w x tr hw hW hx
  have e0 : 0≤e := by linarith only [P0,PE]
  have hmS := hFloor.trans hm
  have MT := sourceSite_monotone_T 9.55 T m e P D J omega hT hmS e0 P0 hDebit hω
  have hJ := source_endpoint_integrated_affine w x tr hw hW hx hAff
  refine le_trans ?_ MT
  have M₁ := mul_le_mul_of_nonneg_right (sub_le_sub_right hm 0.61120) e0
  have M₂ := mul_le_mul_of_nonneg_left PE (sub_nonneg.mpr hFloor)
  have M : (mFloor-0.61120)*P≤2*(m-0.61120)*e := by nlinarith only [M₁,M₂]
  have L := mul_le_mul_of_nonneg_left M (by norm_num [sigma,a,gamma] : (0:ℝ)≤9.55+(sigma:ℝ)+(a:ℝ))
  have E := mul_le_mul_of_nonneg_left hDebit (by norm_num [BE,sigma,a,gamma] : (0:ℝ)≤(BE:ℝ))
  have K := mul_le_mul_of_nonneg_right hC P0
  have JJ : ((a:ℝ)/0.1259)*(D-0.1898*P)≤(a:ℝ)*J := by
    have Q := mul_le_mul_of_nonneg_left hJ (by norm_num [a] : (0:ℝ)≤(a:ℝ))
    convert Q using 1 <;> ring
  have B : (9.55+(sigma:ℝ)+(a:ℝ))*(mFloor-0.61120)*P≤
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e := by
    convert L using 1 <;> ring
  have U : -(BE:ℝ)*omega*P≤-(9.55+(sigma:ℝ))*D+(a:ℝ)*J+(a:ℝ)*0.1898/0.1259*P := by
    change (BE:ℝ)*D≤(BE:ℝ)*(omega*P) at E
    norm_num [BE,sigma,a,gamma] at E JJ ⊢
    nlinarith only [E,JJ]
  calc
    _ ≤ _ := K
    _ = (9.55+(sigma:ℝ)+(a:ℝ))*(mFloor-0.61120)*P+(GE:ℝ)*P+(-(BE:ℝ)*omega*P) := by ring
    _ ≤ _ := add_le_add (add_le_add_right B _) U
    _ = _ := by unfold sourceSite; norm_num [GE,sigma,a,gamma]; ring
#print axioms actual_high_source_payment_from_checked

theorem actual_first_source_payment_from_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61120≤WAvg w x)
    (hDebit : debit w x≤0.192*actualWeightedOptimizer w x tr) :
    0.203888920863*actualWeightedOptimizer w x tr≤sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x) 0 := by
  let P := actualWeightedOptimizer w x tr
  let D := debit w x
  let m := WAvg w x
  let e := WAvg w (fun i=>h (x i))
  have P0 : 0≤P := actualOptimizer_nonneg w x tr hw hW hx
  have PE : P≤2*e := actualWeightedOptimizer_two_entropy w x tr hw hW hx
  have e0 : 0≤e := by linarith only [P0,PE]
  have MT := sourceSite_monotone_T 9.55 T m e P D 0 0.192 hT hm e0 P0 hDebit (by norm_num [gamma])
  refine le_trans ?_ MT
  have G : 0≤2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e :=
    mul_nonneg (mul_nonneg (by norm_num [sigma,a,gamma]) (sub_nonneg.mpr hm)) e0
  change D≤0.192*P at hDebit
  unfold sourceSite
  norm_num [sigma,gamma,a] at G ⊢
  linarith only [G,P0,hDebit]
#print axioms actual_first_source_payment_from_debit
end FranklV22YZS16FeaturePayment

