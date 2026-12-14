import Suite.FKSSamplingCapacityChargedExact

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4400000
set_option linter.unusedSectionVars false

/-- Bounds on the literal front's dependent clone types and rational input,
not on an existential substitute instance. -/
theorem cap_grid_actual_clone_input_budget {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card) (D : ℕ) (x : Fin m→ℕ)
    (B : CapacityGridAnchored ed (fun v=>capGridSlotCount D (capGridVertexMass ed x v)))
    (hD : B.scale=D) (hm : ∀ v,capGridSlotCount D (capGridVertexMass ed x v)≤m) :
    let n := capGridSize V m
    let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
    let A := B.toGridSlots
    Fintype.card A.Piece≤n ∧
    Fintype.card (CapacityClone cnt)≤n ∧
    samplingInputDenBits A.weight≤n*(D.log2+1) ∧
    samplingFairGridBudget A.weight (CapacityClone cnt) n≤capGridCloneBitBudget n (D.log2+1) ∧
    (∀ p : A.Piece,2≤(A.incidence p).card∧(A.incidence p).card≤n) ∧
    Feasible A.incidence (fun p=>(A.weight p:ℝ)) := by
  intro n cnt A
  have hN : Fintype.card A.Piece≤n := by
    have H := A.exact_piece_polynomial (by simpa using hm)
    refine H.trans ?_
    unfold n capGridSize
    apply le_trans _ (le_max_right _ _)
    simp only [Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hClone : Fintype.card (CapacityClone cnt)≤n := by
    have H := CapacityGridSlotInput.exact_clone_vertex_polynomial (E:=Fin m) (cap:=cnt) (by simpa using hm)
    refine H.trans ?_
    unfold n capGridSize
    apply le_trans _ (le_max_right _ _)
    simp only [Fintype.card_fin]
    apply Nat.mul_le_mul_left
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_two]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  have hBits : samplingInputDenBits A.weight≤n*(D.log2+1) := by
    have H := A.total_grid_bits
    change samplingInputDenBits A.weight≤Fintype.card A.Piece*(B.scale.log2+1) at H
    rw [hD] at H
    exact H.trans (Nat.mul_le_mul_right _ hN)
  have hShell : samplingFairGridBudget A.weight (CapacityClone cnt) n≤capGridCloneBitBudget n (D.log2+1) := by
    unfold samplingFairGridBudget capGridCloneBitBudget
    have Hc : max 1 (Fintype.card (CapacityClone cnt))≤n :=
      max_le ((by decide : 1≤2).trans (le_max_left _ _)) hClone
    gcongr
  refine ⟨hN,hClone,hBits,hShell,?_,A.toCloneRefinement.weight_feasible⟩
  intro p
  rw [A.incidence_rank]
  exact ⟨h p.1,(Finset.card_le_univ _).trans <|
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (le_max_right _ _)⟩

/-- Input-level log width, including the zero-label case. -/
theorem cap_grid_rational_input_log_budget {E : Type} [Fintype E] [LinearOrder E] (q : E→ℚ) :
    (capGridInputDen q).log2≤samplingInputDenBits q := by
  have H : capGridInputDen q≤2^samplingInputDenBits q := by
    rw [cap_grid_input_den_eq]
    exact (sampling_input_den_bit_bound q).2
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (cap_grid_input_den_pos q).ne').mpr
  refine H.trans_lt ?_
  rw [pow_succ]
  have h : 0<(2:ℕ)^samplingInputDenBits q := Nat.pow_pos (by decide)
  omega

#print axioms cap_grid_actual_clone_input_budget
#print axioms cap_grid_rational_input_log_budget
end FKS
