import Suite.PPTV15RestoredCompressedGeometry
import Suite.PPTV15TensorSpanProjector
import Suite.PPTV15RealTraceProducts

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F

theorem projector_psd_of_hermitian_idempotent {D : Type} [Fintype D] [DecidableEq D]
    (P : Matrix D D ℂ) (h : P.IsHermitian) (i : P*P=P) : P.PosSemidef := by
  have e : Pᴴ*P=P := by rw [(show Pᴴ=P from h),i]
  rw [← e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem ordinaryTypeProjector_idempotent (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ)) (h : H) :
    ordinaryTypeProjector α U h * ordinaryTypeProjector α U h=ordinaryTypeProjector α U h := by
  classical
  unfold ordinaryTypeProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split_ifs <;> simp

theorem ordinaryBobProjector_hermitian_idempotent (PB : F→Matrix B B ℂ)
    (hp : ∀ i,(PB i).IsHermitian) (hi : ∀ i,PB i*PB i=PB i) (h : H) :
    (ordinaryBobProjector PB h).IsHermitian ∧
      ordinaryBobProjector PB h*ordinaryBobProjector PB h=ordinaryBobProjector PB h := by
  classical
  by_cases hh : h.1=h.2.1
  · simp [ordinaryBobProjector,hh]
  · have hh' (r : R) : ((ordinaryBobShape PB h) r).IsHermitian := by
      by_cases e : r=h.1
      · subst r; simpa [ordinaryBobShape,Function.update_of_ne hh] using hp h.2.2.1
      · by_cases e' : r=h.2.1
        · subst r; simpa [ordinaryBobShape] using hp h.2.2.2
        · simp [ordinaryBobShape,Function.update_of_ne e,Function.update_of_ne e']
    have hi' (r : R) : ordinaryBobShape PB h r*ordinaryBobShape PB h r=ordinaryBobShape PB h r := by
      by_cases e : r=h.1
      · subst r; simpa [ordinaryBobShape,Function.update_of_ne hh] using hi h.2.2.1
      · by_cases e' : r=h.2.1
        · subst r; simpa [ordinaryBobShape] using hi h.2.2.2
        · simp [ordinaryBobShape,Function.update_of_ne e,Function.update_of_ne e']
    have hx := bob_tensor_projector (ordinaryBobShape PB h) hh' hi'
    simpa [ordinaryBobProjector,hh] using And.intro hx.1 hx.2.1

theorem restoredPairBob_hermitian_idempotent (PB : F→Matrix B B ℂ)
    (hp : ∀ i,(PB i).IsHermitian) (hi : ∀ i,PB i*PB i=PB i) (k : ℕ) (p : Option (Fin k×H)) :
    (restoredPairBob PB k p).IsHermitian ∧ restoredPairBob PB k p*restoredPairBob PB k p=restoredPairBob PB k p := by
  classical
  cases p with
  | none => simp [restoredPairBob]
  | some p =>
    rcases p with ⟨j,h⟩
    obtain ⟨ah,ai⟩ := ordinaryBobProjector_hermitian_idempotent PB hp hi h
    let M := restoredBobFactors j (ordinaryBobProjector PB h)
    have he (i : Fin k) : (M i).IsHermitian := by
      by_cases hn : i=j <;> simp [M,restoredBobFactors,hn,ah]
    have ide (i : Fin k) : M i*M i=M i := by
      by_cases hn : i=j <;> simp [M,restoredBobFactors,hn,ai]
    exact ⟨(bob_tensor_projector M he ide).1,(bob_tensor_projector M he ide).2.1⟩

#print axioms ordinaryTypeProjector_idempotent
#print axioms restoredPairBob_hermitian_idempotent
end
end LeanSuite.PPTSlot
