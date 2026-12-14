import Suite.FranklV22YZB20ExactContact
import Suite.FranklV22YZB20Monotone
import Suite.FranklV22YZB23K6Moment
namespace FranklV22YZB23K6CommonBranch
open Real Set
open FranklV22YZB20ActualCommon
open FranklV22YZB20ExactContact (contact_le_actual_cutoff)
open FranklV22YZB20Monotone (common_lower_formula)
open FranklV22YZB20CommonHinge (kfun_bitEntropy)
open FranklV22YZB20UpperCrossing (upperCrossing)
open FranklV22YZB18LiteralIdentity (dh)
open FranklV22YZLateS30RawAccount (originalK originalL)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZB23K6Reciprocal (a1 log_neg')
open FranklV22YZB23K6Moment (a2 a1_deriv gamma gamma1 gamma2 gamma_deriv gamma1_deriv)
open FranklV22ShiftKernelJensen (kfun)

noncomputable def g (x : ℝ) := A0 (x^2)-originalK
noncomputable def common (q x : ℝ) := commonKernel sourceS q x/(sourceS*x)
noncomputable def root (q x : ℝ) := 2*√(g q)*√(g x)

theorem first_branch {q x : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : x∈Icc (0.617:ℝ) 0.712)
    (A : 0<g x)
    (Cut : sourceS^2*g q≤x^2*g x)
    (Hinge : (0.18:ℝ)^2*g x≤sourceS^2*g q) :
    common q x=root q x := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have Q' : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have SQ : sourceS≤q := by norm_num [sourceS]; linarith [Q.1]
  obtain ⟨TP,TM,TE,TL,TF⟩ := actual_common_root_parameters S Q' SQ
  have S0 : 0<sourceS := by norm_num [sourceS]
  have X0 : 0<x := by linarith [X.1]
  have F : kfun originalK (x*x)=x^2*g x := by
    rw [kfun_bitEntropy,←pow_two]
    unfold g A0
    field_simp [X0.ne']
    <;> ring
  have F' : √(kfun originalK (x*x))=x*√(g x) := by
    rw [F,sqrt_mul (sq_nonneg x),sqrt_sq X0.le]
  have GQ : 0<g q := by
    change 0<sourceS*√(g q) at TP
    exact sqrt_pos.mp (pos_of_mul_pos_right TP S0.le)
  have TQ : (tplus sourceS q)^2=sourceS^2*g q := by
    change (sourceS*√(g q))^2=_
    rw [mul_pow,sq_sqrt GQ.le]
  have CX : x≤upperCrossing originalK (tplus sourceS q) :=
    contact_le_actual_cutoff ⟨X0.le,by linarith [X.2]⟩ (by rwa [F,TQ])
  have CY : x≤upperCrossing originalK (tminus sourceS q) :=
    contact_le_actual_cutoff ⟨X0.le,by linarith [X.2]⟩ (TL.le.trans (by rwa [F,TQ]))
  have H : (0.18:ℝ)*√(g x)≤tplus sourceS q := by
    apply (sq_le_sq₀ (by positivity) TP.le).mp
    rwa [mul_pow,sq_sqrt A.le,TQ]
  have D : (tplus sourceS q-tminus sourceS q)*(tplus sourceS q+tminus sourceS q)=dh*0.09 := by
    nlinarith only [TE]
  have D0 := original_hinge_price_range.1.le
  have E : 2*(tplus sourceS q-tminus sourceS q)*(x*√(g x))≤dh*x := by
    apply le_of_mul_le_mul_right _ (add_pos TP TM)
    have EQ : 2*(tplus sourceS q-tminus sourceS q)*(x*√(g x))*(tplus sourceS q+tminus sourceS q)=
        dh*x*(0.18*√(g x)) := by linear_combination (2*x*√(g x))*D
    rw [EQ]
    exact mul_le_mul_of_nonneg_left (H.trans (le_add_of_nonneg_right TM.le)) (mul_nonneg D0 X0.le)
  unfold common commonKernel
  rw [common_lower_formula CX CY,F',min_eq_left (sub_nonneg.mpr E),add_zero]
  change (2*(sourceS*√(g q))*(x*√(g x)))/(sourceS*x)=root q x
  unfold root
  field_simp [S0.ne',X0.ne']
  <;> ring

end FranklV22YZB23K6CommonBranch
#print axioms FranklV22YZB23K6CommonBranch.first_branch

