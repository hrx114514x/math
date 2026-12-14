import Suite.PPTV15DependentBlockPowers
import Suite.PPTV23ClockMaps

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem absorbing_forward_prefix_zero (F : DependentBlockMaps H)
    (sink : I) (rank : I→ℕ)
    (absorbs : ∀ j,j≠sink→F sink j=0)
    (upper : ∀ i j,j≠sink → rank j<rank i+1 → F i j=0)
    (n : ℕ) : ∀ i j,j≠sink → rank j<rank i+n+1 → dependentBlockPow H F n i j=0 := by
  induction n with
  | zero =>
    intro i j h J
    exact upper i j h (by omega)
  | succ n ih =>
    intro i j h J
    rw [dependentBlockPow]
    apply Finset.sum_eq_zero
    intro k _
    by_cases ks : k=sink
    · rw [ks,absorbs j h,LinearMap.zero_comp]
    · by_cases t : rank j<rank k+1
      · rw [upper k j h t,LinearMap.zero_comp]
      · rw [ih i k ks (by omega),LinearMap.comp_zero]

theorem absorbing_forward_assembled_tp (F : DependentBlockMaps H)
    (tp : ∀ i (X : Matrix (H i) (H i) ℂ),∑ j,(F i j X).trace=X.trace)
    (n : ℕ) (X : Matrix (Σ i,H i) (Σ i,H i) ℂ) :
    (iterPositive (assembledBlockLinearMap H F) n X).trace=X.trace := by
  induction n generalizing X with
  | zero => exact assembledBlockChannel_tp H F tp X
  | succ n ih =>
    change (assembledBlockChannel H F (iterPositive (assembledBlockLinearMap H F) n X)).trace=X.trace
    rw [assembledBlockChannel_tp H F tp,ih]

/-- A finite genuine Choi-block channel travelling forward or into a
one-dimensional absorbing sink has an exactly constant trace-one
output once every remaining forward route is too short. -/
theorem absorbing_forward_exact_reset (F : DependentBlockMaps H)
    (sink : I) [Unique (H sink)] (rank : I→ℕ)
    (absorbs : ∀ j,j≠sink→F sink j=0)
    (upper : ∀ i j,j≠sink → rank j<rank i+1 → F i j=0)
    (tp : ∀ i (X : Matrix (H i) (H i) ℂ),∑ j,(F i j X).trace=X.trace)
    (n : ℕ) (hbound : ∀ j,j≠sink → rank j≤n)
    (X : Matrix (Σ i,H i) (Σ i,H i) ℂ) :
    iterPositive (assembledBlockLinearMap H F) n X =
      X.trace • Matrix.stdBasisMatrix (⟨sink,default⟩ : Sigma H) ⟨sink,default⟩ 1 := by
  classical
  let G := assembledBlockLinearMap H F
  let Y := iterPositive G n X
  let e : Sigma H := ⟨sink,default⟩
  have Q (j : I) (js : j≠sink) : diagonalMatrixBlock H Y j=0 := by
    change diagonalMatrixBlock H (iterPositive G n X) j=0
    unfold G
    rw [assembled_positive_power]
    change diagonalMatrixBlock H (assembledBlockChannel H (dependentBlockPow H F n) X) j=0
    rw [diagonal_assembled]
    apply Finset.sum_eq_zero
    intro i _
    rw [absorbing_forward_prefix_zero H F sink rank absorbs upper n i j js
      (by have B:=hbound j js; omega),LinearMap.zero_apply]
  have trY : Y.trace=X.trace := absorbing_forward_assembled_tp H F tp n X
  have trOnly : Y.trace=(diagonalMatrixBlock H Y sink).trace := by
    rw [matrix_trace_by_blocks H Y,Finset.sum_eq_single sink]
    · intro i _ Hi
      rw [Q i Hi,Matrix.trace_zero]
    · simp
  have sole : (diagonalMatrixBlock H Y sink) default default=X.trace := by
    have O : (diagonalMatrixBlock H Y sink).trace=
        (diagonalMatrixBlock H Y sink) default default := by
      simp [Matrix.trace,Finset.univ_unique]
    exact O.symm.trans (trOnly.symm.trans trY)
  change Y=X.trace • Matrix.stdBasisMatrix e e 1
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases V : i=j
  · subst j
    by_cases B : i=sink
    · subst i
      have a0 : a=default := Unique.eq_default _
      have b0 : b=default := Unique.eq_default _
      subst a
      subst b
      simpa [diagonalMatrixBlock,e,Matrix.stdBasisMatrix] using sole
    · have H0 : Y ⟨i,a⟩ ⟨i,b⟩=0 := congrFun (congrFun (Q i B) a) b
      have ne : (⟨i,a⟩ : Sigma H)≠e := fun C=>B (congrArg Sigma.fst C)
      simpa [Ne.symm ne,Matrix.stdBasisMatrix] using H0
  · have H0 : Y ⟨i,a⟩ ⟨j,b⟩=0 := by
      change (iterPositive G n X) ⟨i,a⟩ ⟨j,b⟩=0
      unfold G
      rw [assembled_positive_power]
      change (assembledBlockChannel H (dependentBlockPow H F n) X) ⟨i,a⟩ ⟨j,b⟩=0
      simp [assembledBlockChannel,V]
    by_cases U : (⟨i,a⟩ : Sigma H)=e
    · have W : (⟨j,b⟩ : Sigma H)≠e := fun Q=>V (congrArg Sigma.fst (U.trans Q.symm))
      simpa [U,Ne.symm W,Matrix.stdBasisMatrix] using H0
    · simpa [Ne.symm U,Matrix.stdBasisMatrix] using H0

#print axioms absorbing_forward_prefix_zero
#print axioms absorbing_forward_exact_reset
end
end LeanSuite.PPTSlot
