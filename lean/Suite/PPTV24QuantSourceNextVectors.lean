import Suite.PPTV24QuantSourceLRawMass
import Suite.PPTV24QuantSourceNextProj
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {P : Type} {k s : ℕ} [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "X" => QuantTestAssignment P k

def quantSourceNextVectors (p : X) (j : Fin (12*k^2*s^2)) : L→ℂ := by
  classical
  exact quantSourceBasis (p,(quantOrderedPairEquivFin k s).symm j)

theorem quant_source_next_vector_reality (p : X) (j : Fin (12*k^2*s^2)) (l : L) :
    star (quantSourceNextVectors p j l)=quantSourceNextVectors p j l := by
  unfold quantSourceNextVectors quantSourceBasis
  simp only [Pi.single_apply]
  split_ifs <;> simp

theorem quant_source_test_mask_reality (p : X) (l : L) :
    star (quantSourceTestMask p l)=quantSourceTestMask p l := by
  unfold quantSourceTestMask quantSourceTestVector
  split_ifs <;> simp

theorem quant_source_next_test_sum (p : X) : (∑ j,quantSourceNextVectors (k:=k) (s:=s) p j)=quantSourceTestMask p := by
  classical
  funext l
  simp only [Finset.sum_apply,quantSourceNextVectors,quantSourceBasis,Pi.single_apply]
  by_cases h : l.1=p
  · rw [Finset.sum_eq_single ((quantOrderedPairEquivFin k s) l.2)]
    · have e : l=(p,l.2) := Prod.ext h rfl
      rw [Equiv.symm_apply_apply,if_pos e]
      simp only [quantSourceTestMask,quantSourceTestVector,if_pos h]
    · intro j _ hj
      have ne : l≠(p,(quantOrderedPairEquivFin k s).symm j) := by
        intro eq
        have ee := congrArg Prod.snd eq
        have qq := congrArg (quantOrderedPairEquivFin k s) ee
        exact hj (by simpa using qq.symm)
      simp [ne]
    · simp
  · have ne (j : Fin (12*k^2*s^2)) : l≠(p,(quantOrderedPairEquivFin k s).symm j) :=
      fun e=>h (congrArg Prod.fst e)
    simp [ne,quantSourceTestMask,quantSourceTestVector,h]

#print axioms quant_source_next_test_sum
end
end LeanSuite.PPTSlot

