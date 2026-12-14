import Suite.PPTV15OrdinaryCover
import Suite.PPTV15TotalTrace
import Suite.PPTV15PairedContraction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {R A F D Y : Type} [Fintype R] [Fintype F] [Fintype D] [Fintype Y]
variable [DecidableEq R] [DecidableEq F] [Nonempty F]
variable [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F

noncomputable local instance ordinaryTypeLabelDecidable (α : A) (U : F→Submodule ℂ A)
    (q : AllTests (R:=R) α U) (p : H) : Decidable (validOrdinaryLabel α U q p) :=
  Classical.propDecidable _

def ordinaryTypeProjector (α : A) (U : F→Submodule ℂ A) (h : H) :
    Matrix (AllTests (R:=R) α U×H) (AllTests (R:=R) α U×H) ℂ := by
  classical
  exact Matrix.diagonal (fun p => if p.2=h ∧ validOrdinaryLabel α U p.1 h then 1 else 0)

theorem ordinaryTypeProjector_hermitian (α : A) (U : F→Submodule ℂ A) (h : H) :
    (ordinaryTypeProjector α U h).IsHermitian := by
  classical
  ext i j
  by_cases h' : i=j
  · subst j; simp [ordinaryTypeProjector,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  · simp [ordinaryTypeProjector,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h',Ne.symm h']

theorem ordinaryTypeProjector_fixes_iff (α : A) (U : F→Submodule ℂ A) (h : H)
    (w : (AllTests (R:=R) α U×H)→ℂ) :
    ordinaryTypeProjector α U h*ᵥw=w ↔ w∈ordinaryFirst α U h := by
  classical
  let Q' := ordinaryTypeProjector α U h
  have fixed (q : AllTests (R:=R) α U) (hq : validOrdinaryLabel α U q h) :
      Q'*ᵥ(Pi.single (q,h) 1)=Pi.single (q,h) 1 := by
    rw [Matrix.mulVec_single_one]
    ext p
    by_cases e : p=(q,h)
    · subst p; simp [Q',ordinaryTypeProjector,hq,Matrix.transpose_apply]
    · simp [Q',ordinaryTypeProjector,Matrix.transpose_apply,Matrix.diagonal_apply,e,Ne.symm e,Pi.single_apply]
  constructor
  · intro he
    have hcoords (p : AllTests (R:=R) α U×H) :
        (if p.2=h ∧ validOrdinaryLabel α U p.1 h then w p else 0)=w p := by
      have e := congrFun he p
      rw [ordinaryTypeProjector,Matrix.mulVec_diagonal] at e
      split_ifs at e ⊢ <;> simpa using e
    have e : w=∑ q : AllTests (R:=R) α U,
        if validOrdinaryLabel α U q h then (w (q,h))•(Pi.single (q,h) 1 : (AllTests (R:=R) α U×H)→ℂ) else 0 := by
      ext ⟨q,p⟩
      simp only [Finset.sum_apply]
      by_cases pp : p=h
      · subst p
        rw [Finset.sum_eq_single q]
        · by_cases hq : validOrdinaryLabel α U q h
          · simp [hq]
          · simpa [hq] using (hcoords (q,h)).symm
        · intro qq _ hne
          by_cases hhq : validOrdinaryLabel α U qq h <;>
            simp [hhq,Pi.single_apply,Prod.mk.injEq,Ne.symm hne]
        · simp
      · have e := (hcoords (q,p)).symm
        have ew : w (q,p)=0 := by simpa [pp] using e
        rw [ew]
        symm
        exact Finset.sum_eq_zero (fun qq _ => by
          by_cases hhq : validOrdinaryLabel α U qq h <;> simp [hhq,Pi.single_apply,Prod.mk.injEq,pp])
    rw [e]
    apply Submodule.sum_mem
    intro q _
    split_ifs with hq
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,hq,rfl⟩)
    · exact Submodule.zero_mem _
  · intro he
    have hle : ordinaryFirst α U h≤LinearMap.ker (Q'.mulVecLin-LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro v ⟨q,hq,rfl⟩
      change Q'*ᵥ(Pi.single (q,h) 1)-Pi.single (q,h) 1=0
      rw [fixed q hq,sub_self]
    exact sub_eq_zero.mp (hle he)

theorem trace_diag_label_kronecker {L Y : Type} [Fintype L] [Fintype Y] [DecidableEq L]
    (m : L→ℂ) (V : Matrix Y Y ℂ) (C : Matrix (L×Y) (L×Y) ℂ) :
    ((Matrix.diagonal m ⊗ₖ V)*C).trace =
      ∑ p, m p*(V*diagonalLabelBlock C p).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.diagonal_apply,diagonalLabelBlock,Matrix.submatrix_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single p]
  · simp [mul_assoc]
  · intro p' _ h
    simp [Ne.symm h]
  · simp

theorem diagBlock_entryContract {L Y D : Type} [Fintype D]
    (C : Matrix (L×D) (L×D) ℂ) (X : Matrix (D×Y) (D×Y) ℂ) (p : L) :
    diagonalLabelBlock (entryContract C X) p=contractLocal (diagonalLabelBlock C p) X := rfl

/-- The actual grouped type expectation in the next Choi map is
exactly the sum of designated blocks. This transfers the one-label
ordinary estimates to the source's U'_h. -/
theorem ordinaryType_projection_trace (α : A) (U : F→Submodule ℂ A) (h : H)
    (C : Matrix ((AllTests (R:=R) α U×H)×D) ((AllTests (R:=R) α U×H)×D) ℂ)
    (X : Matrix (D×Y) (D×Y) ℂ) (V : Matrix Y Y ℂ) :
    (((ordinaryTypeProjector α U h) ⊗ₖ V)*entryContract C X).trace =
      ∑ q : AllTests (R:=R) α U,
        if validOrdinaryLabel α U q h then (V*contractLocal (diagonalLabelBlock C (q,h)) X).trace else 0 := by
  classical
  unfold ordinaryTypeProjector
  rw [trace_diag_label_kronecker]
  rw [Fintype.sum_prod_type]
  simp only [diagBlock_entryContract]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh
    simp [hh]
  · simp

#print axioms ordinaryTypeProjector_fixes_iff
#print axioms ordinaryType_projection_trace
end
end LeanSuite.PPTSlot
