import Suite.FranklV22YZLateS30RawAccount

namespace FranklV22YZLateS30RawAccount
open Set Finset
open scoped BigOperators

section LiteralReceipt
variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]

/-- The joint mass contributed to one literal deterministic receipt by
two independent original arm words. -/
noncomputable def receiptJoint (v : C→ℝ) (w : C→I→ℝ)
    (b : (C×I)→(C×I)→J) (j : J) (p q : C×I) : ℝ := by
  classical
  exact if b p q=j then flatMass v w p*flatMass v w q else 0

noncomputable def receiptMass (v : C→ℝ) (w : C→I→ℝ)
    (b : (C×I)→(C×I)→J) (j : J) : ℝ := ∑ q,∑ p,receiptJoint v w b j p q

noncomputable def receiptCondition (v : C→ℝ) (w : C→I→ℝ)
    (b : (C×I)→(C×I)→J) (defaultWord : C×I) (j : J) (p q : C×I) : ℝ := by
  classical
  exact if receiptMass v w b j=0 then
      (if p=defaultWord then 1 else 0)*(if q=defaultWord then 1 else 0)
    else receiptJoint v w b j p q/receiptMass v w b j

theorem receiptJoint_nonneg {v : C→ℝ} {w : C→I→ℝ}
    (V : ∀ c,0≤v c) (W : ∀ c i,0≤w c i)
    (b : (C×I)→(C×I)→J) (j : J) (p q : C×I) :
    0≤receiptJoint v w b j p q := by
  classical
  unfold receiptJoint flatMass
  split
  · exact mul_nonneg (mul_nonneg (V p.1) (W p.1 p.2)) (mul_nonneg (V q.1) (W q.1 q.2))
  · exact le_rfl

theorem receiptMass_nonneg {v : C→ℝ} {w : C→I→ℝ}
    (V : ∀ c,0≤v c) (W : ∀ c i,0≤w c i)
    (b : (C×I)→(C×I)→J) (j : J) : 0≤receiptMass v w b j :=
  Finset.sum_nonneg (fun q _=>Finset.sum_nonneg (fun p _=>receiptJoint_nonneg V W b j p q))

/-- The explicit conditional fibre of the original deterministic two-arm
receipt. Zero-probability labels use a harmless arbitrary normalized
word-pair and contribute no mass to any score. -/
noncomputable def receiverOfReceipt (v : C→ℝ) (w : C→I→ℝ)
    (b : (C×I)→(C×I)→J) (defaultWord : C×I)
    (V : ∀ c,0≤v c) (W : ∀ c i,0≤w c i) :
    ReceiverFiber (J:=J) v w := by
  classical
  let mass := receiptMass v w b
  let cell := receiptCondition v w b defaultWord
  have J0 := receiptJoint_nonneg V W b
  have M0 := receiptMass_nonneg V W b
  refine ⟨mass,cell,M0,?_,?_,?_⟩
  · intro j p q
    unfold cell receiptCondition
    split
    · exact mul_nonneg (by split <;> norm_num) (by split <;> norm_num)
    · exact div_nonneg (J0 j p q) (M0 j)
  · intro j
    by_cases Z : receiptMass v w b j=0
    · simp [cell,receiptCondition,Z,←Finset.sum_mul]
    · simp only [cell,receiptCondition,Z,if_false,←Finset.sum_div]
      exact div_self Z
  · intro p q
    have E (j : J) : mass j*cell j p q=receiptJoint v w b j p q := by
      by_cases Z : mass j=0
      · have A : receiptJoint v w b j p q≤mass j := by
          unfold mass receiptMass
          exact (Finset.single_le_sum (fun k _=>J0 j k q) (Finset.mem_univ p)).trans
            (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>J0 j l k)) (Finset.mem_univ q))
        have B : receiptJoint v w b j p q=0 := le_antisymm (A.trans_eq Z) (J0 j p q)
        rw [Z,zero_mul,B]
      · unfold cell receiptCondition
        rw [if_neg Z]
        field_simp [Z] <;> ring
    simp_rw [E,receiptJoint]
    simp

open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZEarlyRawTransfer (sourceT)

/-- The literal deterministic receiver of two independent original arm
words suffices. In particular no assumed scalar account and no external
product equality has to be passed separately. -/
theorem original_labelledLower_le_literal_receipt_core
    (r : Row) (v : C→ℝ) (w z : C→I→ℝ) (m : ℝ)
    (b : (C×I)→(C×I)→J) (defaultWord : C×I)
    (M : 0.6112≤m) (MU : m<1)
    (V0 : ∀ c,0≤v c) (V1 : ∑ c,v c=1) (W0 : ∀ c i,0≤w c i)
    (W1 : ∀ c,∑ i,w c i=1) (Z : ∀ c i,z c i∈Set.Icc (0:ℝ) 1)
    (Mean : ∑ c,v c*(∑ i,w c i*z c i)=m) :
    labelledLower r v w z m≤rawLabelledCore (r.allowance:ℝ)
      (receiverOfReceipt v w b defaultWord V0 W0) z m/sourceT := by
  exact original_labelledLower_le_raw_core r (receiverOfReceipt v w b defaultWord V0 W0)
    z m M MU V1 W1 Z Mean

end LiteralReceipt
end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.receiverOfReceipt

#print axioms FranklV22YZLateS30RawAccount.original_labelledLower_le_literal_receipt_core
