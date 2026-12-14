import Suite.PPTActivationSinkCompletion
import Suite.PPTActivationActualRepresentedSeed
import Suite.PPTV22ScaledForward

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
open PPTActivationRepresented (PPTChoiPositive)
noncomputable section
set_option maxHeartbeats 1200000
local notation "J" => PPTChoi.choi

section generic
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem assembled_choi_actual_complex_ppt (G : DependentBlockMaps H)
    (h : ∀ i j,PPTChoiPositive (J (G i j))) :
    PPTChoiPositive (J (assembledBlockLinearMap H G)) := by
  refine ⟨assembled_choi_psd H G (fun i j=>(h i j).1),?_⟩
  change (ptWord (J (assembledBlockLinearMap H G))).PosSemidef
  rw [assembled_choi_eq_sum,ptWord_sum]
  simp_rw [pairBlockLift_ptWord]
  have K (s : Finset (I×I)) :
      (∑ ij∈s,pairBlockLift H ij.1 ij.2 (ptWord (J (G ij.1 ij.2)))).PosSemidef := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0:Matrix _ _ ℂ).PosSemidef)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (pairBlockLift_psd H a.1 a.2 _ (h a.1 a.2).2).add ih
  exact K _

end generic

section finite
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem complex_outgoing_deficit_transpose_psd (X : ForwardChoi H) (g : ℚ)
    (hg : (g:ℝ)≤1) (hp : ∀ i j,(X i j).PosSemidef)
    (ht : ∀ i j,(X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0)
    (hz : ∀ i j,j.val≠i.val+1→X i j=0) (i : Fin (m+2)) :
    ((outgoingDeficit H X i)ᵀ).PosSemidef := by
  unfold outgoingDeficit
  simp only [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_sum,Matrix.transpose_transpose]
  have M (j : Fin (m+2)) (ne : j.val≠i.val+1) : marginalL (X i j)=0 := by
    rw [hz i j ne]
    ext p q
    simp [marginalL]
  by_cases h : i.val+1<m+2
  · let j : Fin (m+2) := ⟨i.val+1,h⟩
    rw [Finset.sum_eq_single j]
    · apply psd_1_sub_of_trace _ (LeanSuite.GlueV10.marginalL_psd (hp i j)) g _ hg
      rw [link_input_marginal_trace,ht,if_pos rfl]
    · intro k _ ne
      exact M k (fun eq=>ne (Fin.ext eq))
    · simp
  · have z : (∑ j,marginalL (X i j))=0 := Finset.sum_eq_zero (fun j _=>
      M j (fun eq=>h (eq ▸ j.isLt)))
    rw [z,sub_zero]
    exact Matrix.PosSemidef.one

theorem absorbing_completion_block_actual_complex_ppt (X : ForwardChoi H)
    (links : ∀ i j,PPTChoiPositive (X i j))
    (D : ∀ i,((outgoingDeficit H X i)ᵀ).PosSemidef)
    (i j : Option (Fin (m+2))) :
    PPTChoiPositive (J (absorbingCompletion H X i j)) := by
  cases i <;> cases j
  · have P := prepareMap_choi_ppt (1:Matrix Unit Unit ℂ) (1:Matrix Unit Unit ℂ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one Matrix.transpose_one Matrix.transpose_one
    exact ⟨P.1,P.2.1.symm ▸ P.1⟩
  · rw [absorbingCompletion,choi_linear_zero]
    exact ⟨Matrix.PosSemidef.zero,show (0:Matrix _ _ ℂ).PosSemidef from Matrix.PosSemidef.zero⟩
  case some.none i =>
    rw [absorbingCompletion,prepareMap_choi]
    have P := kronecker_psd_explicit ((outgoingDeficit H X i)ᵀ) (1:Matrix Unit Unit ℂ) (D i) Matrix.PosSemidef.one
    refine ⟨P,?_⟩
    change (((outgoingDeficit H X i)ᵀ) ⊗ₖ (1:Matrix Unit Unit ℂ)ᵀ).PosSemidef
    rwa [Matrix.transpose_one]
  · rw [absorbingCompletion,choi_mapFromChoi]
    exact links _ _

/-- Actual complex (not necessarily PT-invariant) blocks. The
trace-preserving sink uses the transposed input trace deficit, and
the original path corner survives without any depolarizing term. -/
theorem actual_complex_absorbing_completion (X : ForwardChoi H) (g : ℚ)
    (G : (g:ℝ)≤1) (L : ∀ i j,PPTChoiPositive (X i j))
    (ht : ∀ i j,(X i j).trace=if j.val=i.val+1 then (g:ℂ) else 0)
    (hz : ∀ i j,j.val≠i.val+1→X i j=0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    let T := assembledBlockLinearMap (absorbingTypes H) (absorbingCompletion H X)
    let e : Sigma (absorbingTypes H) := ⟨none,()⟩
    PPTChoiPositive (J T) ∧ (∀ Z,(T Z).trace=Z.trace) ∧
      ¬productSeparable (J (iterPositive T m)) ∧
      ∀ Z,iterPositive T (m+1) Z=Z.trace•Matrix.stdBasisMatrix e e 1 := by
  let A := absorbingTypes H
  let F := absorbingCompletion H X
  let T := assembledBlockLinearMap A F
  have D := complex_outgoing_deficit_transpose_psd H X g G (fun i j=>(L i j).1) ht hz
  have Tr := absorbing_completion_tp H X
  refine ⟨assembled_choi_actual_complex_ppt A F (absorbing_completion_block_actual_complex_ppt H X L D),
    assembledBlockChannel_tp A F Tr,?_,?_⟩
  · intro S
    rw [assembled_positive_power] at S
    have Q := assembled_choi_separable_blocks A (dependentBlockPow A F m) S (some 0) (some (Fin.last (m+1)))
    change productSeparable (J (dependentBlockPow (absorbingTypes H)
      (absorbingCompletion H X) m (some 0) (some (Fin.last (m+1))))) at Q
    rw [absorbing_completion_original_power] at Q
    exact hn Q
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
      (by intro j ne; cases j with
          | none=>exact (ne rfl).elim
          | some j=>change j.val≤m+1; omega) Z

#print axioms absorbing_completion_block_actual_complex_ppt
#print axioms actual_complex_absorbing_completion
end finite
end
end LeanSuite.PPTSlot
