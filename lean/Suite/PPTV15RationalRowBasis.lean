import Suite.PPTV15RationalSpanSelection

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F]

theorem independent_columns_mulVec_injective {K : Type} [Fintype K]
    (e : K→D→ℚ) (he : LinearIndependent ℚ e) :
    Function.Injective fun w : K→ℚ => (fun i j => e j i : Matrix D K ℚ)*ᵥw := by
  have hlin := Fintype.linearIndependent_iff.mp he
  intro c d hed
  change (fun i j => e j i : Matrix D K ℚ)*ᵥc=(fun i j => e j i : Matrix D K ℚ)*ᵥd at hed
  have z : ∑ j,(c j-d j)•e j=0 := by
    ext i
    have r := congrFun hed i
    simp only [Matrix.mulVec,dotProduct] at r
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply]
    apply sub_eq_zero.mpr
    simpa only [mul_comm] using r
  ext j
  exact sub_eq_zero.mp (hlin _ z j)

theorem castColumnCombination {K : Type} [Fintype K]
    (E : Matrix D K ℚ) (c : K→ℚ) (e : D→ℚ)
    (h : ∑ j,c j•(fun d => E d j)=e) :
    (fun d => (e d:ℂ)) = ∑ j,(c j:ℂ)•(fun d => (E d j:ℂ)) := by
  ext d
  have eq := congrArg (fun s : ℚ => (s:ℂ)) (congrFun h d)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul] at eq ⊢
  exact eq.symm

/-- A rational row basis can be extracted from the actual rows. Over
the complex field it gives exactly the same homogeneous constraints. -/
theorem rational_row_basis_same_complex_kernel (X : Matrix F D ℚ) :
    ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ,
      Function.Injective (fun w : Fin n→ℚ => E*ᵥw) ∧
      ∀ v : D→ℂ, cplxRatBasis X*ᵥv=0 ↔ (cplxRatBasis E)ᴴ*ᵥv=0 := by
  classical
  let G : F→D→ℚ := fun i d => X i d
  obtain ⟨e,he,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range G)
  let K := Module.finrank ℚ (Submodule.span ℚ (Set.range G))
  let E : Matrix D (Fin K) ℚ := fun d j => e j d
  refine ⟨K,E,independent_columns_mulVec_injective e hli,fun v => ?_⟩
  have Ee (j : Fin K) : (fun d => (cplxRatBasis E)ᴴ j d)=(fun d => (e j d:ℂ)) := by
    ext d
    simp [Matrix.conjTranspose_apply,E,cplxRatBasis]
  constructor
  · intro hx
    ext j
    obtain ⟨i,eq⟩ := he j
    have h := congrFun hx i
    change (fun d => (X i d:ℂ)) ⬝ᵥ v=0 at h
    change (fun d => (cplxRatBasis E)ᴴ j d) ⬝ᵥ v=0
    rw [Ee,← eq]
    exact h
  · intro he
    ext i
    have hG : G i∈Submodule.span ℚ (Set.range e) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hG
    have h' := castColumnCombination E w (G i) hw
    change (fun d => (G i d:ℂ)) ⬝ᵥ v=0
    rw [h']
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_assoc,← Finset.mul_sum]
    have eq := congrFun he j
    change (fun d => (cplxRatBasis E)ᴴ j d) ⬝ᵥ v=0 at eq
    rw [Ee] at eq
    change (w j:ℂ)*((fun d => (e j d:ℂ)) ⬝ᵥ v)=0
    rw [eq,mul_zero]

#print axioms rational_row_basis_same_complex_kernel
end
end LeanSuite.PPTSlot
