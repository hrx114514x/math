import Suite.MatroidV10PrivateRoundingIteration
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V I : Type} [Fintype I] [DecidableEq I]

/-- An actual positive boundary step for any finite collection of
linear rank and box inequalities. Every old tight row is preserved
and a new row becomes tight. Feasibility holds on the whole segment. -/
theorem private_finite_linear_boundary_move
    (row : I → (V → ℝ) →ₗ[ℝ] ℝ) (bound : I → ℝ)
    (y dir : V → ℝ) (hy : ∀ i,row i y≤bound i)
    (hTangent : ∀ i,row i y=bound i → row i dir=0)
    (hRising : ∃ i,0<row i dir) :
    ∃ t : ℝ,0<t ∧
      (∀ s,0≤s → s≤t → ∀ i,row i (y+s•dir)≤bound i) ∧
      ((Finset.univ : Finset I).filter (fun i => row i y=bound i)) ⊂
        ((Finset.univ : Finset I).filter (fun i => row i (y+t•dir)=bound i)) := by
  classical
  let rising := (Finset.univ : Finset I).filter (fun i => 0<row i dir)
  let limit (i : I) := (bound i-row i y)/row i dir
  have hNon : rising.Nonempty := by
    obtain ⟨i,hi⟩ := hRising
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image rising limit hNon
  have hiP : 0<row i dir := (Finset.mem_filter.mp hi).2
  have hiN : row i y≠bound i := fun h => hiP.ne' (hTangent i h)
  have hP : 0<limit i := div_pos (sub_pos.mpr (lt_of_le_of_ne (hy i) hiN)) hiP
  refine ⟨limit i,hP,?_,?_⟩
  · intro s hs0 hsT j
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hp : 0<row j dir
    · have hj := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
      have hSJ : s≤limit j := hsT.trans hj
      have hSJ' := (le_div_iff₀ hp).mp hSJ
      linarith only [hSJ']
    · have h := mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_not_gt hp)
      linarith only [hy j,h]
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro j hj
      have hEq := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [map_add,map_smul,hEq,hTangent j hEq]⟩
    · intro hEq
      have hNew : row i (y+limit i•dir)=bound i := by
        rw [map_add,map_smul,smul_eq_mul]
        have hh : limit i*row i dir=bound i-row i y := div_mul_cancel₀ _ hiP.ne'
        linarith only [hh]
      have hM : i∈(Finset.univ : Finset I).filter (fun j => row j (y+limit i•dir)=bound j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNew⟩
      have hOld : i∈(Finset.univ : Finset I).filter (fun j => row j y=bound j) := hEq.symm ▸ hM
      exact hiN (Finset.mem_filter.mp hOld).2

#print axioms private_finite_linear_boundary_move
end
end MatroidBounds
