import Suite.PPTV15OrdinaryTensor
import Suite.PPTV15ProjectionMarginalBound
import Suite.PPTV15BobProductProjectors
import Suite.PPTV15ChoiPSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {I R A B : Type} [Fintype I] [Fintype R] [Fintype A] [Fintype B]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B]
local notation "D" => (R→A)
local notation "Y" => (R→B)
local notation "M" => Matrix (D×Y) (D×Y) ℂ
local notation "form" => LeanSuite.GlueV10.form

def ordinaryCoeffMass (c : D→I→ℂ) : ℝ :=
  (Fintype.card (I×Y):ℝ)*(∑ j : D×Y, ∑ i : I×Y, ‖(if i.2=j.2 then c j.1 i.1 else 0)‖^2)

/-- Actual restricted-subspace trace bound from simple marked words.
Bob columns are genuine products of local projection columns. The
coefficient matrix for Alice's fixed finite word span is independent
of the old state and small parameter. -/
theorem ordinary_projection_trace_from_words (X : M) (hX : X.PosSemidef)
    (P : Matrix D D ℂ) (hP : P.IsHermitian) (hPi : P*P=P)
    (Q : R→Matrix B B ℂ) (hQ : ∀ r, (Q r).IsHermitian) (hQi : ∀ r, Q r*Q r=Q r)
    (a : I→R→A→ℂ) (c : D→I→ℂ)
    (hc : ∀ d, (fun x => P x d)=∑ i,c d i•tensorProductVec (a i))
    (C : ℝ)
    (hC : ∀ i (y : Y), (form X
        (tensorProductVec_regroup_factor (a i) (fun r j => Q r j (y r)))
        (tensorProductVec_regroup_factor (a i) (fun r j => Q r j (y r)))).re ≤ C) :
    ((P ⊗ₖ tensorProductMatrix Q)*X).trace.re ≤ ordinaryCoeffMass (B:=B) c*C := by
  classical
  let Q₀ := tensorProductMatrix Q
  let E := P ⊗ₖ Q₀
  have ⟨qH,qI,qC⟩ := bob_tensor_projector Q hQ hQi
  have hE : E.IsHermitian := by
    change (P ⊗ₖ Q₀)ᴴ=P ⊗ₖ Q₀
    rw [kronecker_conjTranspose_explicit,(show Pᴴ=P from hP),
      (show Q₀ᴴ=Q₀ from qH)]
  have hEi : E*E=E := by
    change (P ⊗ₖ Q₀)*(P ⊗ₖ Q₀)=P ⊗ₖ Q₀
    rw [← Matrix.mul_kronecker_mul,hPi,qI]
  let gen (p : I×Y) := tensorProductVec_regroup_factor (a p.1) (fun r j => Q r j (p.2 r))
  let cs (z : D×Y) (p : I×Y) : ℂ := if p.2=z.2 then c z.1 p.1 else 0
  have he (z : D×Y) : (fun p => E p z)=∑ i, cs z i•gen i := by
    ext p
    simp only [E,Matrix.kroneckerMap_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    have eq (i : I) : (∑ y : Y, cs z (i,y)*gen (i,y) p)=c z.1 i*gen (i,z.2) p := by
      rw [Finset.sum_eq_single z.2]
      · simp [cs]
      · intro y _ h
        simp [cs,h]
      · simp
    simp_rw [eq,gen,tensorProductVec_regroup_factor]
    rw [show Q₀ p.2 z.2=tensorProductVec (fun r j => Q r j (z.2 r)) p.2 from congrFun (qC z.2) p.2]
    have h := congrFun (hc z.1) p.1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact projection_trace_bound X E hX hE hEi gen cs he C (fun p => hC p.1 p.2)

#print axioms ordinary_projection_trace_from_words
end
end LeanSuite.PPTSlot
