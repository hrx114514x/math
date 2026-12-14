import Suite.FranklV22YZS12CalibratedGeometry
import Suite.FranklV22YZActualConditionalGate

namespace FranklV22YZS12PastSigns
open Real Set Finset FranklV22YZS12GateOptimizer FranklV22YZS12CalibratedGeometry
open FranklV22YZActualConditionalGate FranklV22YZActualSecondPlane FranklV22YZOriginalGateJensen
open FranklV22ShiftEntropyConcave
open scoped BigOperators
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

noncomputable def upMoment (w x f : I→ℝ) (t : ℝ) := ∑ i,w i*(if t≤x i then f i else 0)
noncomputable def dnMoment (w x f : I→ℝ) (t : ℝ) := ∑ i,w i*(if t≤x i then 0 else f i)

private theorem threshold_forms (w x f : I→ℝ) (t : ℝ) :
    thresholdScore w x f t=(upMoment w x f t)^2+(dnMoment w x f t)^2/(1-aAbove w x t) := by
  have E₁ : (∑ i∈univ.filter (fun i=>t≤x i),w i*f i)=upMoment w x f t := by
    unfold upMoment
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  have E₂ : (∑ i∈univ.filter (fun i=>x i<t),w i*f i)=dnMoment w x f t := by
    unfold dnMoment
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases T : t≤x i
    · simp [T,not_lt.mpr T]
    · simp [T,lt_of_not_ge T]
  have E₃ : (∑ i∈univ.filter (fun i=>t≤x i),w i*x i)=aAbove w x t := by
    unfold aAbove WAvg
    rw [sum_filter]
    simp_rw [mul_ite,mul_zero]
  unfold thresholdScore
  rw [E₁,E₂,E₃]

private theorem lower_moment_vanishes_at_cap (w x f : I→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hA : aAbove w x t=1) : dnMoment w x f t=0 := by
  let B := dnMoment w x (fun _=>1) t
  have B0 : 0≤B := by
    unfold B dnMoment
    exact sum_nonneg (fun i _=>mul_nonneg (hw i) (by split_ifs <;> norm_num))
  have B1 : B+aAbove w x t≤1 := by
    unfold B dnMoment aAbove WAvg
    rw [←sum_add_distrib]
    refine le_trans (sum_le_sum ?_) hW.le
    intro i _
    by_cases T : t≤x i
    · simpa [T] using mul_le_of_le_one_right (hw i) (hx i).2
    · simp [T]
  have BZ : B=0 := le_antisymm (by linarith only [B1,hA]) B0
  unfold dnMoment
  apply sum_eq_zero
  intro i _
  by_cases T : t≤x i
  · simp [T]
  · have W : w i≤B := by
      unfold B dnMoment
      have H := single_le_sum (f:=fun j=>w j*(if t≤x j then (0:ℝ) else 1))
        (fun j (_ : j∈(univ:Finset I))=>by dsimp only; split_ifs <;> simp [hw])
        (mem_univ i)
      simpa only [if_neg T,mul_one] using H
    have Z : w i=0 := le_antisymm (W.trans_eq BZ) (hw i)
    simp [Z]

noncomputable def pastSignLocalPayoff (d : Choice) (w x : I→ℝ) (signLabel : I→C) :=
  ∑ k,traceMass w signLabel k*
    (∑ i,∑ j,tracePosterior w signLabel k i*tracePosterior w signLabel k j*h (sourcePair d (x i) (x j)))

theorem paid_calibrated_threshold_after_sign_jensen (d : Choice) (w x : I→ℝ) (signLabel : I→C) (u : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    thresholdScore w x (fun i=>gateFeature d (x i)) u≤pastSignLocalPayoff d w x signLabel := by
  let v := tracePosterior w signLabel
  let a := traceMass w signLabel
  let f := fun i=>gateFeature d (x i)
  have H (r : I→ℝ) : WAvg w r=∑ k,a k*WAvg (v k) r := by
    unfold WAvg
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    dsimp only [a,v]
    simp_rw [←sum_mul,tracePosterior_reassembles w signLabel hw]
  have K := actual_gate_jensen a
    (fun k=>upMoment (v k) x f u) (fun k=>dnMoment (v k) x f u) (fun k=>aAbove (v k) x u)
    (traceMass_nonneg w signLabel hw) (traceMass_total w signLabel hW)
    (fun k=>(hold_gate_denominator (v k) x u (tracePosterior_nonneg w signLabel hw k)
      (tracePosterior_total w signLabel hW k) hx).1)
    (fun k=>lower_moment_vanishes_at_cap (v k) x f u (tracePosterior_nonneg w signLabel hw k)
      (tracePosterior_total w signLabel hW k) hx)
  have J : thresholdScore w x f u≤∑ k,a k*thresholdScore (v k) x f u := by
    simp_rw [threshold_forms]
    have L₁ : upMoment w x f u=∑ k,a k*upMoment (v k) x f u := H _
    have L₂ : dnMoment w x f u=∑ k,a k*dnMoment (v k) x f u := H _
    have L₃ : aAbove w x u=∑ k,a k*aAbove (v k) x u := H _
    rwa [L₁,L₂,L₃]
  refine le_trans J (sum_le_sum ?_)
  intro k _
  exact mul_le_mul_of_nonneg_left
    (actual_calibrated_gate_threshold d (v k) x u (tracePosterior_nonneg w signLabel hw k)
      (tracePosterior_total w signLabel hW k) hx) (traceMass_nonneg w signLabel hw k)
#print axioms paid_calibrated_threshold_after_sign_jensen
end FranklV22YZS12PastSigns
