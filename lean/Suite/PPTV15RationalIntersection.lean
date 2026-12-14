import Suite.PPTV15RationalKernelBasis
import Suite.PPTV15RationalSpanBasis

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]

def RationalColumnSpan (U : Submodule ℂ (D→ℂ)) : Prop :=
  ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ, ∀ v : D→ℂ,
    v∈U ↔ ∃ w : Fin n→ℂ, cplxRatBasis E*ᵥw=v

theorem rational_span_exact_projector (U : Submodule ℂ (D→ℂ)) (hU : RationalColumnSpan U) :
    ∃ P : Matrix D D ℚ, (cplxRat P).IsHermitian ∧ cplxRat P*cplxRat P=cplxRat P ∧
      ∀ v : D→ℂ, v∈U ↔ cplxRat P*ᵥv=v := by
  obtain ⟨n,E,hE⟩ := hU
  obtain ⟨m,B,hi,hB⟩ := rational_span_select_basis E
  obtain ⟨hP,hPi⟩ := rational_basis_projection_complex B hi
  refine ⟨rationalGramProj B,hP,hPi,fun v => ?_⟩
  rw [hE v,hB v]
  constructor
  · rintro ⟨w,rfl⟩
    exact rationalProj_fixes_complex_span B hi w
  · intro e
    obtain ⟨w,h⟩ := rational_projector_apply_into_span B v
    exact ⟨w,h.trans e⟩

/-- Exact rational intersection closure over ℂ. This is the
nontrivial algebraic step justifying the source's rational C0
overlap spanning data. -/
theorem rational_column_span_inf (U V : Submodule ℂ (D→ℂ))
    (hU : RationalColumnSpan U) (hV : RationalColumnSpan V) :
    RationalColumnSpan (U⊓V) := by
  obtain ⟨P,_,_,hP⟩ := rational_span_exact_projector U hU
  obtain ⟨Q,_,_,hQ⟩ := rational_span_exact_projector V hV
  let A : Matrix (D⊕D) D ℚ := fun i j => Sum.elim (fun r => (1-P) r j) (fun r => (1-Q) r j) i
  have hPQ (v : D→ℂ) : cplxRatBasis A*ᵥv=0 ↔ v∈U⊓V := by
    have ep : cplxRat (1-P)=(1:Matrix D D ℂ)-cplxRat P := by
      ext i j
      simp [cplxRat,Matrix.one_apply,apply_ite]
    have eq : cplxRat (1-Q)=(1:Matrix D D ℂ)-cplxRat Q := by
      ext i j
      simp [cplxRat,Matrix.one_apply,apply_ite]
    have eL (d : D) : (cplxRatBasis A*ᵥv) (Sum.inl d)=(cplxRat (1-P)*ᵥv) d := rfl
    have eR (d : D) : (cplxRatBasis A*ᵥv) (Sum.inr d)=(cplxRat (1-Q)*ᵥv) d := rfl
    constructor
    · intro e
      refine ⟨(hP v).mpr ?_,(hQ v).mpr ?_⟩
      · have hh : cplxRat (1-P)*ᵥv=0 := funext fun d => (eL d).symm.trans (congrFun e (Sum.inl d))
        rw [ep,Matrix.sub_mulVec,Matrix.one_mulVec] at hh
        exact (sub_eq_zero.mp hh).symm
      · have hh : cplxRat (1-Q)*ᵥv=0 := funext fun d => (eR d).symm.trans (congrFun e (Sum.inr d))
        rw [eq,Matrix.sub_mulVec,Matrix.one_mulVec] at hh
        exact (sub_eq_zero.mp hh).symm
    · intro hv
      ext i
      rcases i with i|i
      · rw [eL,ep,Matrix.sub_mulVec,Matrix.one_mulVec,(hP v).mp hv.1,sub_self]
        rfl
      · rw [eR,eq,Matrix.sub_mulVec,Matrix.one_mulVec,(hQ v).mp hv.2,sub_self]
        rfl
  obtain ⟨E,_,_,he⟩ := rational_complex_kernel_columns A
  obtain ⟨n,B,_,hB⟩ := rational_span_select_basis E
  refine ⟨n,B,fun v => ?_⟩
  rw [← hPQ v,he]
  exact hB v

#print axioms rational_column_span_inf
end
end LeanSuite.PPTSlot
