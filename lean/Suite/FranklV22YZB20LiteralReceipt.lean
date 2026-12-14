import Suite.FranklV22YZB20ActualCommon

namespace FranklV22YZB20LiteralReceipt
open Real Set Finset
open FranklV22YZLateS30LiteralPrefix (commonMass commonLaw common_law_exact_factor)
open FranklV22YZLateS30RawAccount (historyCommonU historyVar historyHinge flatMass)
open FranklV22YZB18LiteralIdentity (commonSlack)
open FranklV22YZB20ActualCommon (tplus commonKernel original_B20_copied_common_slack_nonnegative)

/-- Actual finite pushed-forward copied trace. Its original marginal—not an
arbitrary comparison law—supplies the expected B.20 common kernel. -/
theorem original_B20_literal_copied_receipt
    {I C : Type*} [Fintype I] [Fintype C]
    (law : I→ℝ) (copied : I→C) (defaultWord : I) (x : I→ℝ) (m q : ℝ)
    (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (M : m∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    let v := commonMass law copied
    let w := commonLaw law copied defaultWord
    let z := fun (_ : C) (i : I)=>x i
    0≤commonSlack m (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z)
      (tplus m q) (∑ i,law i*commonKernel m q (x i)) := by
  classical
  dsimp only
  obtain ⟨V0,V1,W0,W1,_,Marginal⟩ := common_law_exact_factor law copied defaultWord A N
  have H := original_B20_copied_common_slack_nonnegative
    (commonMass law copied) (commonLaw law copied defaultWord) (fun (_ : C) (i : I)=>x i)
    m q V0 V1 W0 W1 (fun _ i=>X i) M Q MQ
  have E : (∑ c,commonMass law copied c*
      (∑ i,commonLaw law copied defaultWord c i*commonKernel m q (x i))) =
      (∑ i,law i*commonKernel m q (x i)) := by
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_mul]
    change (∑ c,flatMass (commonMass law copied) (commonLaw law copied defaultWord)
      (c,i))*commonKernel m q (x i)=_
    rw [Marginal]
  exact E ▸ H

/-- The same B.20 common support survives true finite unresolved-mask
averaging. Each record computes its own finite genuine copied trace. -/
theorem original_B20_mask_average
    {I C Aidx : Type*} [Fintype I] [Fintype C] [Fintype Aidx]
    (a : Aidx→ℝ) (law : Aidx→I→ℝ) (copied : Aidx→I→C) (defaultWord : I)
    (x : Aidx→I→ℝ) (m q : Aidx→ℝ)
    (A0 : ∀ j,0≤a j) (W0 : ∀ j i,0≤law j i) (W1 : ∀ j,∑ i,law j i=1)
    (X : ∀ j i,x j i∈Icc (0:ℝ) 1)
    (M : ∀ j,m j∈Icc (0.6112:ℝ) 0.640) (Q : ∀ j,q j∈Icc (0.629:ℝ) 0.800)
    (MQ : ∀ j,m j≤q j) :
    0≤∑ j,a j*(let v := commonMass (law j) (copied j)
      let w := commonLaw (law j) (copied j) defaultWord
      let z := fun (_ : C) (i : I)=>x j i
      commonSlack (m j) (historyCommonU v w z) (historyVar v w z (m j)) (historyHinge v w z)
        (tplus (m j) (q j)) (∑ i,law j i*commonKernel (m j) (q j) (x j i))) :=
  Finset.sum_nonneg fun j _=>mul_nonneg (A0 j)
    (original_B20_literal_copied_receipt (law j) (copied j) defaultWord (x j)
      (m j) (q j) (W0 j) (W1 j) (X j) (M j) (Q j) (MQ j))

end FranklV22YZB20LiteralReceipt
#print axioms FranklV22YZB20LiteralReceipt.original_B20_mask_average

