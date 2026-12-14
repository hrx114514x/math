import Suite.RankV10EquationRowShear
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace PPTRank
open scoped Matrix

/-- Normalization of the actual polynomial normal matrix after
localization. No assumption on the redundant bottom rows is needed. -/
theorem actual_koszul_clean_block_unit_jacobian_has_normalizing_GL
    {K T R : Type*} [Fintype K] [DecidableEq K] [CommRing R]
    (A : Matrix K K R) (B : Matrix T K R) (hA : IsUnit A.det) (x : K→R)
    (w : K⊕T→R) (hTop : ∀ i,w (Sum.inl i)=(A *ᵥ x) i)
    (hBottom : ∀ i,w (Sum.inr i)=(B *ᵥ x) i) :
    ∃ E : (K⊕T→R)≃ₗ[R](K⊕T→R), E w=Sum.elim x (fun _ => 0) := by
  let e := LinearEquiv.sumArrowLequivProdArrow K T R R
  let a := A.toLinearEquiv (Pi.basisFun R K) hA
  let b : (K→R)→ₗ[R](T→R) := Matrix.toLin' B
  have ha : a x=A *ᵥ x := by
    change Matrix.toLin (Pi.basisFun R K) (Pi.basisFun R K) A x=_
    rw [Matrix.toLin_eq_toLin']
    rfl
  have hb : b x=B *ᵥ x := rfl
  let E₀ := (a.symm.prodCongr (LinearEquiv.refl R (T→R))).trans (equationRowShear b)
  have hSplit : e w=(a x,b x) := by
    apply Prod.ext
    · funext i
      exact (hTop i).trans (congrFun ha i).symm
    · funext i
      exact (hBottom i).trans (congrFun hb i).symm
  refine ⟨(e.trans E₀).trans e.symm,?_⟩
  change e.symm (E₀ (e w))=_
  rw [hSplit,equation_row_change_reduces_normal_plus_redundant_coordinates a b x]
  apply e.injective
  rw [e.apply_symm_apply]
  ext i <;> rfl

#print axioms actual_koszul_clean_block_unit_jacobian_has_normalizing_GL
end PPTRank
