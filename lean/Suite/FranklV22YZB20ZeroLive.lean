import Suite.FranklV22YZB20ExactContact

namespace FranklV22YZB20ZeroLive
open Real Set Finset
open FranklV22YZB20ActualCommon
open FranklV22YZB20CommonHinge (commonPrice)
open FranklV22YZB20UpperCrossing (upperCrossing actual_upper_crossing)
open FranklV22YZB20ExactContact (actual_B20_contact_at_fit)
open FranklV22YZLateS30RawAccount (historyCommonU historyVar historyHinge historyE oneMean originalK)
open FranklV22YZB18LiteralIdentity (dh commonSlack commonBaseline)
open FranklV22YZEarlyTangent (A0)
open FranklV22ShiftKernelGlue (minorant)
open FranklV10MaskedConstants (bitEntropy)

theorem original_common_kernel_zero {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    commonKernel m q 0=0 := by
  obtain ⟨TP,TM,R,LE1,LE2⟩ := actual_common_root_parameters M Q MQ
  have QQ : q^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg q,pow_le_one₀ (by linarith [Q.1]) (by linarith [Q.2])⟩
  have CP := actual_upper_crossing original_common_k_range.1 TP QQ LE2
  have CM := actual_upper_crossing original_common_k_range.1 TM QQ (LE1.le.trans LE2)
  unfold commonKernel commonPrice minorant
  rw [if_pos CP.pos.le,if_pos CM.pos.le]
  simp [FranklV22ShiftActualMinorant.kzero]

noncomputable def weights (m q : ℝ) : Unit→Bool→ℝ :=
  fun _ i=>if i then m/q else 1-m/q
def rates (q : ℝ) : Unit→Bool→ℝ :=
  fun _ i=>if i then q else 0
noncomputable def oneCell : Unit→ℝ := fun _=>1

/-- B.20(d): exact equality of the common-support inequality for the
zero/live law and its constant copied label. -/
theorem original_B20_zero_live_exact {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    historyCommonU oneCell (weights m q) (rates q)=m^2*A0 (q^2) ∧
    historyVar oneCell (weights m q) (rates q) m=0 ∧
    historyHinge oneCell (weights m q) (rates q)=0 ∧
    commonSlack m (historyCommonU oneCell (weights m q) (rates q))
      (historyVar oneCell (weights m q) (rates q) m) (historyHinge oneCell (weights m q) (rates q))
      (tplus m q) (∑ c,oneCell c*(∑ i,weights m q c i*commonKernel m q (rates q c i)))=0 := by
  have M0 : 0<m := by linarith [M.1]
  have Q0 : 0<q := by linarith [Q.1]
  have h0 : bitEntropy 0=0 := by simp [bitEntropy,FranklV10Coupling.entropyTerm]
  have HM (j : Unit) : oneMean (weights m q) (rates q) j=m := by
    simp [oneMean,weights,rates,Fintype.sum_bool,Q0.ne']
  have HU : historyCommonU oneCell (weights m q) (rates q)=m^2*A0 (q^2) := by
    simp only [historyCommonU,Fintype.sum_unique,Fintype.sum_bool,weights,rates,oneCell,
      Bool.false_eq_true,if_false,if_true,mul_zero,zero_mul,h0,add_zero,zero_add,one_mul]
    unfold A0
    rw [pow_two q]
    field_simp [Q0.ne'] <;> ring
  have HV : historyVar oneCell (weights m q) (rates q) m=0 := by
    simp [historyVar,HM,oneCell]
  have HH : historyHinge oneCell (weights m q) (rates q)=0 := by
    simp [historyHinge,HM,oneCell,max_eq_left (show (0.09:ℝ)-m≤0 by linarith [M.1])]
  refine ⟨HU,HV,HH,?_⟩
  have H := actual_B20_contact_at_fit M Q MQ
  have EK : commonKernel m q q=2*(A0 (q^2)-originalK)*(m*q) :=
    (div_eq_iff (mul_pos M0 Q0).ne').mp H
  have ET : (tplus m q)^2=m^2*(A0 (q^2)-originalK) := by
    have U := (actual_common_root_parameters M Q MQ).1
    have R : 0≤A0 (q^2)-originalK := by
      change 0<m*√(A0 (q^2)-originalK) at U
      exact (sqrt_pos.mp (pos_of_mul_pos_right U M0.le)).le
    unfold tplus
    rw [mul_pow,sq_sqrt R]
  simp only [HU,HV,HH,Fintype.sum_unique,Fintype.sum_bool,weights,rates,oneCell,
    Bool.false_eq_true,if_false,if_true,original_common_kernel_zero M Q MQ,EK,zero_mul,mul_zero,
    zero_add,add_zero,one_mul,commonSlack,commonBaseline,sub_zero,ET]
  field_simp [Q0.ne'] <;> ring

end FranklV22YZB20ZeroLive
#print axioms FranklV22YZB20ZeroLive.original_B20_zero_live_exact
