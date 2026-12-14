import Suite.PPTActivationSinkPower
import Suite.PPTV22DeficitPSD
import Suite.PPTV22BlockSeparable
import Mathlib.Data.Fintype.Option

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
local notation "J" => PPTChoi.choi

abbrev absorbingTypes {I : Type} (H : I→Type) : Option I→Type
  | none => Unit
  | some i => H i

instance {I : Type} (H : I→Type) [∀ i,Fintype (H i)] :
    ∀ i : Option I,Fintype (absorbingTypes H i)
  | none => inferInstanceAs (Fintype Unit)
  | some i => inferInstanceAs (Fintype (H i))

instance {I : Type} (H : I→Type) [∀ i,DecidableEq (H i)] :
    ∀ i : Option I,DecidableEq (absorbingTypes H i)
  | none => inferInstanceAs (DecidableEq Unit)
  | some i => inferInstanceAs (DecidableEq (H i))

instance {I : Type} (H : I→Type) : Unique (absorbingTypes H none) := inferInstanceAs (Unique Unit)

variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

def absorbingCompletion (X : ForwardChoi H) : DependentBlockMaps (absorbingTypes H)
  | some i, some j => mapFromChoi (X i j)
  | some i, none => prepareMap (outgoingDeficit H X i) (1 : Matrix Unit Unit ℂ)
  | none, some _ => 0
  | none, none => prepareMap (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)

theorem absorbing_completion_tp (X : ForwardChoi H) (i : Option (Fin (m+2)))
    (Z : Matrix (absorbingTypes H i) (absorbingTypes H i) ℂ) :
    (∑ j,(absorbingCompletion H X i j Z).trace)=Z.trace := by
  cases i with
  | none =>
    rw [Fintype.sum_option]
    simp [absorbingCompletion,prepareMap,Matrix.trace_smul]
  | some i =>
    rw [Fintype.sum_option]
    rw [add_comm]
    simpa [absorbingCompletion,prepareMap,Matrix.trace_smul] using
      outgoing_trace_fill_identity H X i Z

theorem absorbing_completion_block_ppt (X : ForwardChoi H)
    (links : ∀ i j,RationalPPTLink (X i j))
    (deficit : ∀ i,(outgoingDeficit H X i).PosSemidef ∧
      (outgoingDeficit H X i)ᵀ=outgoingDeficit H X i)
    (i j : Option (Fin (m+2))) :
    let A := J (absorbingCompletion H X i j)
    A.PosSemidef ∧ ptWord A=A ∧ ptLabel A=A := by
  dsimp only
  cases i <;> cases j
  · exact prepareMap_choi_ppt _ _ Matrix.PosSemidef.one Matrix.PosSemidef.one
      Matrix.transpose_one Matrix.transpose_one
  · rw [absorbingCompletion,choi_linear_zero]
    exact ⟨Matrix.PosSemidef.zero,rfl,rfl⟩
  · exact prepareMap_choi_ppt _ _ (deficit _).1 Matrix.PosSemidef.one
      (deficit _).2 Matrix.transpose_one
  · rw [absorbingCompletion,choi_mapFromChoi]
    exact ⟨(links _ _).1,(links _ _).2.1,(links _ _).2.2.1⟩

theorem absorbing_completion_original_power (X : ForwardChoi H) (n : ℕ)
    (i j : Fin (m+2)) :
    dependentBlockPow (absorbingTypes H) (absorbingCompletion H X) n (some i) (some j)=
      dependentBlockPow H (fun i j=>mapFromChoi (X i j)) n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [dependentBlockPow]
    rw [Fintype.sum_option]
    simp only [absorbingCompletion,LinearMap.zero_comp,zero_add,ih]

theorem absorbing_completion_actual (X : ForwardChoi H)
    (g : ℚ) (Hg : (g:ℝ)≤1)
    (links : ∀ i j,RationalPPTLink (X i j))
    (ht : ∀ i j,(X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0)
    (hz : ∀ i j,j.val≠i.val+1→X i j=0)
    (notSep : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    let T := assembledBlockLinearMap (absorbingTypes H) (absorbingCompletion H X)
    let e : Sigma (absorbingTypes H) := ⟨none,()⟩
    ((J T).PosSemidef ∧ ptWord (J T)=J T ∧ ptLabel (J T)=J T) ∧
    (∀ Z,(T Z).trace=Z.trace) ∧ (¬productSeparable (J (iterPositive T m))) ∧
    ∀ Z,iterPositive T (m+1) Z=Z.trace • Matrix.stdBasisMatrix e e 1 := by
  dsimp only
  let A := absorbingTypes H
  let F := absorbingCompletion H X
  let T := assembledBlockLinearMap A F
  have d := (source_deficits_psd_real H X g Hg links ht hz).1
  have P (i j : Option (Fin (m+2))) := absorbing_completion_block_ppt H X links d i j
  have Tr := absorbing_completion_tp H X
  refine ⟨assembled_choi_both_pt A F (fun i j=>(P i j).1)
    (fun i j=>(P i j).2.1) (fun i j=>(P i j).2.2),?_,?_,?_⟩
  · exact assembledBlockChannel_tp A F Tr
  · intro S
    rw [assembled_positive_power] at S
    have L := assembled_choi_separable_blocks A (dependentBlockPow A F m) S (some 0) (some (Fin.last (m+1)))
    change productSeparable (J (dependentBlockPow (absorbingTypes H)
      (absorbingCompletion H X) m (some 0) (some (Fin.last (m+1))))) at L
    rw [absorbing_completion_original_power] at L
    exact notSep L
  · intro Z
    let r : Option (Fin (m+2))→ℕ := fun i=>i.elim (m+2) (·.val)
    exact absorbing_forward_exact_reset A F none r
      (by intro j ne; cases j with | none=>exact (ne rfl).elim | some _=>rfl)
      (by
        intro i j ne B
        cases j with
        | none => exact (ne rfl).elim
        | some j =>
          cases i with
          | none => rfl
          | some i =>
            change j.val < i.val+1 at B
            change mapFromChoi (X i j)=0
            apply choi_injective_actual
            rw [choi_mapFromChoi,hz i j (ne_of_lt B),choi_linear_zero])
      Tr (m+1)
      (by
        intro j ne
        cases j with
        | none => exact (ne rfl).elim
        | some j =>
          change j.val≤m+1
          omega)
      Z

#print axioms absorbing_completion_original_power
#print axioms absorbing_completion_actual
end
end LeanSuite.PPTSlot
