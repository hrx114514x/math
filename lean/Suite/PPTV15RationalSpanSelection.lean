import Suite.PPTV15RationalProjectorRange
import Suite.PPTV15EntryRational

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F]

theorem ratMulVec_cast (X : Matrix D F ℚ) (v : F→ℚ) :
    cplxRatBasis X*ᵥ(fun j => (v j:ℂ))=(fun i => ((X*ᵥv) i:ℂ)) := by
  ext i
  simp only [cplxRatBasis,Matrix.mulVec,dotProduct,Matrix.map_apply,Rat.cast_sum,Rat.cast_mul] <;> rfl

theorem rationalColumn_mem_span (X : Matrix D F ℚ) (j : F) :
    (fun i => X i j)∈Submodule.span ℚ (Set.range (fun j i => X i j)) :=
  Submodule.subset_span ⟨j,rfl⟩

/-- Rational elimination for a consistent system with rational
right-hand side. A rational basis can be chosen from the actual
columns, and its explicit rational Gram projector witnesses that a
solution over ℂ to a rational rhs already has a rational solution. -/
theorem rational_linear_solution_of_complex (X : Matrix D F ℚ) (b : D→ℚ)
    (h : ∃ v : F→ℂ, cplxRatBasis X*ᵥv=(fun i => (b i:ℂ))) :
    ∃ v : F→ℚ, X*ᵥv=b := by
  classical
  let G : F→D→ℚ := fun j i => X i j
  obtain ⟨e,he,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range G)
  let K := Fin (Module.finrank ℚ (Submodule.span ℚ (Set.range G)))
  let E : Matrix D K ℚ := fun i j => e j i
  have hE : Function.Injective fun w : K→ℚ => E*ᵥw := by
    have hlin := Fintype.linearIndependent_iff.mp hli
    intro c d hed
    change E*ᵥc=E*ᵥd at hed
    have eq : (fun i => (∑ j,(c j-d j)*e j i))=0 := by
      ext i
      have r := congrFun hed i
      simp only [Matrix.mulVec,dotProduct,E] at r
      simp only [Pi.zero_apply,sub_mul,Finset.sum_sub_distrib]
      have e1 : (∑ j,c j*e j i)=(∑ j,d j*e j i) := by
        simpa only [mul_comm] using r
      exact sub_eq_zero.mpr e1
    have z : ∑ j,(c j-d j)•e j=0 := by
      ext i
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq i
    ext j
    exact sub_eq_zero.mp (hlin _ z j)
  let P := rationalGramProj E
  have hh (j : F) : ∃ w : K→ℚ, E*ᵥw=G j := by
    have hj : G j∈Submodule.span ℚ (Set.range e) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hj
    have eq : E*ᵥw=∑ i,w i•e i := by
      ext i
      simp [Matrix.mulVec,dotProduct,E,mul_comm] <;> rfl
    exact ⟨w,eq.trans hw⟩
  have hpG : cplxRat P*cplxRatBasis X=cplxRatBasis X := by
    ext i j
    obtain ⟨w,hw⟩ := hh j
    have er : (fun i => (X i j:ℂ))=cplxRatBasis E*ᵥ(fun k => (w k:ℂ)) := by
      rw [ratMulVec_cast,hw]
    have eq := rationalProj_fixes_complex_span E hE (fun k => (w k:ℂ))
    rw [← er] at eq
    exact congrFun eq i
  obtain ⟨v,hv⟩ := h
  have hp : cplxRat P*ᵥ(fun i => (b i:ℂ))=(fun i => (b i:ℂ)) := by
    rw [← hv,Matrix.mulVec_mulVec,hpG]
  have hp' : P*ᵥb=b := by
    ext i
    apply Rat.cast_injective (α:=ℂ)
    have e : (fun j => ((P*ᵥb) j:ℂ))=(fun i => (b i:ℂ)) := by
      rwa [← ratMulVec_cast]
    exact congrFun e i
  obtain ⟨w,hw⟩ := (rationalGramProj_fixes_iff E (rationalGram_invertible_of_injective E hE) b).mp hp'
  have hb : b∈Submodule.span ℚ (Set.range G) := by
    rw [← hspan,← hw]
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨w,?_⟩
    ext i
    simp [Matrix.mulVec,dotProduct,E,mul_comm] <;> rfl
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hb
  refine ⟨w,?_⟩
  rw [← hw]
  ext i
  simp [Matrix.mulVec,dotProduct,G,mul_comm]

#print axioms rational_linear_solution_of_complex
end
end LeanSuite.PPTSlot
