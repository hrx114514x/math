import Suite.PPTV15RationalRowBasis

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq D]

theorem rationalColumn_factorization {K : Type} [Fintype K] (X : Matrix D F ℚ)
    (E : Matrix D K ℚ) (w : F→K→ℚ) (hw : ∀ j, E*ᵥw j=(fun d => X d j)) :
    cplxRatBasis E*cplxRatBasis (fun i j => w j i : Matrix K F ℚ)=cplxRatBasis X := by
  ext i j
  have h := congrFun (ratMulVec_cast E (w j)) i
  have e := congrFun (hw j) i
  rw [e] at h
  exact h

/-- Uniformly select a rational independent basis spanning the same
complex column space as any supplied rational generating matrix. -/
theorem rational_span_select_basis (X : Matrix D F ℚ) :
    ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ,
      Function.Injective (fun w : Fin n→ℚ => E*ᵥw) ∧
      ∀ v : D→ℂ, (∃ c, cplxRatBasis X*ᵥc=v) ↔ (∃ c, cplxRatBasis E*ᵥc=v) := by
  classical
  let G : F→D→ℚ := fun j d => X d j
  obtain ⟨e,he,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range G)
  let n := Module.finrank ℚ (Submodule.span ℚ (Set.range G))
  let E : Matrix D (Fin n) ℚ := fun i j => e j i
  refine ⟨n,E,independent_columns_mulVec_injective e hli,fun v => ?_⟩
  have hExpand (j : F) : ∃ w : Fin n→ℚ, E*ᵥw=G j := by
    have hG : G j∈Submodule.span ℚ (Set.range e) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨w,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hG
    refine ⟨w,?_⟩
    rw [← h]
    ext i
    simp [Matrix.mulVec,dotProduct,E,mul_comm] <;> rfl
  choose w hw using hExpand
  have hReverse (j : Fin n) : ∃ c : F→ℚ, X*ᵥc=e j := by
    obtain ⟨i,hi⟩ := he j
    refine ⟨Pi.single i (1:ℚ),?_⟩
    rw [Matrix.mulVec_single_one,← hi]
    rfl
  choose c hc using hReverse
  have hE := rationalColumn_factorization X E w hw
  have hX := rationalColumn_factorization E X c hc
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨cplxRatBasis (fun i j => w j i : Matrix (Fin n) F ℚ)*ᵥa,by
      rwa [Matrix.mulVec_mulVec,hE]⟩
  · rintro ⟨a,ha⟩
    exact ⟨cplxRatBasis (fun i j => c j i : Matrix F (Fin n) ℚ)*ᵥa,by
      rwa [Matrix.mulVec_mulVec,hX]⟩

#print axioms rational_span_select_basis
end
end LeanSuite.PPTSlot
