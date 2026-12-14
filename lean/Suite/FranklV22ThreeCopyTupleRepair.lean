import Suite.FranklV22ThreeCopyIidRepair
import Suite.FranklV22ThreeCopyFlagTests

namespace FranklV22ThreeCopyTupleRepair
open Finset FranklV22ThreeCopyRepairKernel FranklV22ThreeCopyIidRepair FranklV22ThreeCopyFlagTests
noncomputable section
variable {I T A : Type*} [Fintype I] [Fintype T] [Fintype A] [DecidableEq I] [DecidableEq A]

def pairLaw (r : A→ℝ) (K : A→A→ℝ) (z : A×A) := r z.1*K z.1 z.2

theorem pairLaw_first (r : A→ℝ) (K : A→A→ℝ) (hK : ∀ a,∑ b,K a b=1) (a : A) :
    (∑ z : A×A,if z.1=a then pairLaw r K z else 0)=r a := by
  rw [Fintype.sum_prod_type]
  have hh (a' : A) :
      (∑ b,if a'=a then pairLaw r K (a',b) else 0)=(if a'=a then r a else 0) := by
    by_cases h : a'=a
    · subst a'
      simp only [if_true,pairLaw,←mul_sum,hK,mul_one]
    · simp [h]
  simp_rw [hh]
  simp

theorem pairLaw_second (r : A→ℝ) (K : A→A→ℝ) (b : A) :
    (∑ z : A×A,if z.2=b then pairLaw r K z else 0)=transported K r b := by
  rw [Fintype.sum_prod_type]
  unfold transported
  apply sum_congr rfl
  intro a _
  simp [pairLaw]

/-- The complete joint tuple repair has the old product conditional law
on its first arms, not just the right per-coordinate marginals. -/
theorem repaired_tuple_first (r : A→ℝ) (K : A→A→ℝ) (hK : ∀ a,∑ b,K a b=1) (x : I→A) :
    (∑ z : I→A×A,if ∀ i,(z i).1=x i then ∏ i,pairLaw r K (z i) else 0)=∏ i,r (x i) := by
  trans (∏ i,∑ b : A×A,if b.1=x i then pairLaw r K b else 0)
  · convert product_event (I:=I) (fun _ => pairLaw r K) (fun i b => b.1=x i) using 1
    all_goals
      apply sum_congr rfl
      intro z _
      split_ifs <;> rfl
  · simp_rw [pairLaw_first r K hK]

/-- Full conditional-iid law after applying the same repair with
private independent randomness to every arm. -/
theorem repaired_tuple_second (r : A→ℝ) (K : A→A→ℝ) (y : I→A) :
    (∑ z : I→A×A,if ∀ i,(z i).2=y i then ∏ i,pairLaw r K (z i) else 0)=
      ∏ i,transported K r (y i) := by
  trans (∏ i,∑ b : A×A,if b.2=y i then pairLaw r K b else 0)
  · convert product_event (I:=I) (fun _ => pairLaw r K) (fun i b => b.2=y i) using 1
    all_goals
      apply sum_congr rfl
      intro z _
      split_ifs <;> rfl
  · simp_rw [pairLaw_second r K]

end
end FranklV22ThreeCopyTupleRepair
#print axioms FranklV22ThreeCopyTupleRepair.repaired_tuple_first
#print axioms FranklV22ThreeCopyTupleRepair.repaired_tuple_second
