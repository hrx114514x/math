import Suite.PPTV15TensorPSD
import Suite.PPTV15CompressionTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R B : Type} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq B]
local notation "form" => LeanSuite.GlueV10.form

theorem projector_quadSize_contract (P : Matrix B B ℂ) (hP : P.IsHermitian) (hPP : P*P=P) (v : B→ℂ) :
    quadSize (P*ᵥv)≤quadSize v := by
  have e : (1-P)ᴴ*(1-P)=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(show Pᴴ=P from hP)]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hPP]
    simp
  have h : (1-P).PosSemidef := by
    rw [← e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hh := (Complex.nonneg_iff.mp (h.2 v)).1
  change 0≤(form (1-P) v v).re at hh
  have hF : form (1-P) v v=form (1:Matrix B B ℂ) v v-form P v v := by
    simp only [LeanSuite.GlueV10.form,Matrix.sub_mulVec,dotProduct_sub]
  have hT := LeanSuite.GlueV10.pullback_form (1:Matrix B B ℂ) P v
  rw [(show Pᴴ=P from hP),Matrix.mul_one,hPP,form_one_real] at hT
  rw [hF,hT,form_one_real,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at hh
  linarith

theorem projector_column_quadSize (P : Matrix B B ℂ) (hP : P.IsHermitian) (hPP : P*P=P) (b : B) :
    quadSize (fun j => P j b)≤1 := by
  have h := projector_quadSize_contract P hP hPP (Pi.single b 1)
  rw [Matrix.mulVec_single_one] at h
  have e : quadSize (Pi.single b (1:ℂ))=1 := by
    unfold quadSize
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Pi.single_apply,hc]
    · simp
  rw [e] at h
  exact h

/-- Bob's restricted tensor projector is the actual tensor product
of fixed local projectors, and a column is a literal simple product
of local projected coordinate vectors. -/
theorem bob_tensor_projector (Q : R→Matrix B B ℂ)
    (hQ : ∀ r, (Q r).IsHermitian) (hi : ∀ r, Q r*Q r=Q r) :
    (tensorProductMatrix Q).IsHermitian ∧
      tensorProductMatrix Q*tensorProductMatrix Q=tensorProductMatrix Q ∧
      ∀ w : R→B, (fun y => tensorProductMatrix Q y w)=tensorProductVec (fun r y => Q r y (w r)) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · change (tensorProductMatrix Q)ᴴ=tensorProductMatrix Q
    rw [tensorProductMatrix_conjTranspose]
    exact congrArg tensorProductMatrix (funext (fun r => hQ r))
  · rw [tensorProductMatrix_mul]
    exact congrArg tensorProductMatrix (funext hi)

#print axioms projector_column_quadSize
#print axioms bob_tensor_projector
end
end LeanSuite.PPTSlot
