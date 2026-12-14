import Suite.PPTV15RationalTensorSpan
import Suite.PPTV15BobProductProjectors

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- The actual tensor product projector has exactly the product-word
span as fixed vectors, including non-product superpositions. -/
theorem tensorProductMatrix_fixes_wordSpan (U : R→Submodule ℂ (A→ℂ))
    (P : R→Matrix A A ℂ) (h : ∀ r v, P r*ᵥv=v ↔ v∈U r)
    (hi : ∀ r, P r*P r=P r) (w : (R→A)→ℂ) :
    tensorProductMatrix P*ᵥw=w ↔ w∈productWordSpan U := by
  classical
  let T := tensorProductMatrix P
  constructor
  · intro hw
    have hc (j : R→A) : (fun x => T x j)∈productWordSpan U := by
      apply Submodule.subset_span
      refine ⟨fun r a => P r a (j r),fun r => ?_,rfl⟩
      apply (h r _).mp
      have e : P r*ᵥPi.single (j r) 1=(fun x => P r x (j r)) := Matrix.mulVec_single_one _ _
      change P r*ᵥ(fun x => P r x (j r))=(fun x => P r x (j r))
      rw [← e,Matrix.mulVec_mulVec,hi r]
    have e : ∑ j,w j•(fun x => T x j)=T*ᵥw := by
      ext x
      simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [← hw,← e]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hc j))
  · intro hw
    have hs : productWordSpan U≤LinearMap.ker (T.mulVecLin-LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro v ⟨a,ha,rfl⟩
      change T*ᵥtensorProductVec a-tensorProductVec a=0
      rw [tensorProductMatrix_mulVec]
      have e : (fun r => P r*ᵥa r)=a := funext (fun r => (h r _).mpr (ha r))
      rw [e,sub_self]
    exact sub_eq_zero.mp (hs hw)

#print axioms tensorProductMatrix_fixes_wordSpan
end
end LeanSuite.PPTSlot
