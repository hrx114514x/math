import Suite.FranklV22YZB20ActualCommon

namespace FranklV22YZB20ExactContact
open Real Set
open FranklV22YZB20ActualCommon
open FranklV22YZB20UpperCrossing (level upperCrossing)
open FranklV22YZB20CommonHinge (commonPrice kfun_bitEntropy)
open FranklV22YZB18LiteralIdentity (dh)
open FranklV22YZLateS30RawAccount (originalK)
open FranklV22YZEarlyTangent (A0)
open FranklV22ShiftKernelGlue (minorant)
open FranklV22ShiftKernelJensen (kfun)

theorem contact_le_actual_cutoff {k t q : ℝ} (Q : q∈Icc (0:ℝ) 1)
    (H : t^2≤kfun k (q*q)) : q≤upperCrossing k t := by
  unfold upperCrossing
  refine le_csSup ⟨1,?_⟩ ⟨Q,H⟩
  intro v V
  exact V.1.2

theorem actual_B20_contact_at_fit {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    commonKernel m q q/(m*q)=2*(A0 (q^2)-originalK) := by
  obtain ⟨TP,TM,TE,TL,TF⟩ := actual_common_root_parameters M Q MQ
  let r := √(A0 (q^2)-originalK)
  have M0 : 0<m := by linarith [M.1]
  have Q0 : 0<q := by linarith [Q.1]
  have QQ : q∈Icc (0:ℝ) 1 := ⟨Q0.le,by linarith [Q.2]⟩
  have R0 : 0<r := by
    change 0<m*r at TP
    exact pos_of_mul_pos_right TP M0.le
  have R2 : r*r=A0 (q^2)-originalK := by
    dsimp [r]
    rw [←pow_two,sq_sqrt]
    exact (sqrt_pos.mp R0).le
  have F : kfun originalK (q*q)=(q*r)^2 := by
    rw [kfun_bitEntropy,mul_pow,pow_two r,R2,←pow_two q]
    unfold A0
    field_simp [(sq_pos_of_pos Q0).ne']
    <;> ring
  have F' : √(kfun originalK (q*q))=q*r := by
    rw [F,sqrt_sq (mul_nonneg Q0.le R0.le)]
  have QP : q≤upperCrossing originalK (tplus m q) :=
    contact_le_actual_cutoff QQ (by simpa only [pow_two] using TF)
  have QM : q≤upperCrossing originalK (tminus m q) :=
    contact_le_actual_cutoff QQ (by simpa only [pow_two] using TL.le.trans TF)
  have DM : 0≤dh := original_hinge_price_range.1.le
  have D : (tplus m q-tminus m q)*(tplus m q+tminus m q)=dh*0.09 := by
    nlinarith only [TE]
  have C : 2*(tplus m q-tminus m q)*(q*r)≤dh*q := by
    have S : 0<tplus m q+tminus m q := add_pos TP TM
    have B : 0.18*r≤tplus m q+tminus m q := by
      change 0.18*r≤m*r+tminus m q
      nlinarith only [TM,mul_nonneg (show 0≤m-0.18 by linarith [M.1]) R0.le]
    apply le_of_mul_le_mul_right _ S
    have EQ : 2*(tplus m q-tminus m q)*(q*r)*(tplus m q+tminus m q)=
        dh*q*(0.18*r) := by linear_combination (2*q*r)*D
    rw [EQ]
    exact mul_le_mul_of_nonneg_left B (mul_nonneg DM Q0.le)
  unfold commonKernel commonPrice minorant
  rw [if_pos QP,if_pos QM,F']
  have E : (2*tplus m q*(q*r)-tplus m q^2+tplus m q^2) ≤
      (2*tminus m q*(q*r)-tminus m q^2+tminus m q^2+dh*q) := by linarith only [C]
  rw [min_eq_left E]
  change (2*(m*r)*(q*r)-(m*r)^2+(m*r)^2)/(m*q)=_
  rw [←R2]
  field_simp [M0.ne',Q0.ne'] <;> ring

end FranklV22YZB20ExactContact
#print axioms FranklV22YZB20ExactContact.actual_B20_contact_at_fit

