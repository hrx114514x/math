import Suite.PPTProductZerosRectangularPPTAssembly
import Suite.PPTProductZerosSymmetricMonomials
import Suite.PPTProductZerosSymmetricOrbitSpan

namespace LeanSuite.PPTSlot
open Matrix
open LeanSuite.GlueV10 (form)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 2000000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem pencil_product_form_choi_hs (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (u : A→ℂ) (v : B→ℂ)
    (ur : ∀ i,star (u i)=u i) :
    form (PPTChoi.choi F) (prodVec u v) (prodVec u v) =
      hsPair (pencilInputProjector v) (F (pencilInputProjector u)) := by
  nth_rw 2 [←pencil_mapFromChoi_original F]
  simp only [form,Matrix.mulVec,dotProduct,prodVec,Pi.star_apply,star_mul',ur,
    mapFromChoi,hsPair,pencilInputProjector,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.mul_sum,star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ i,∑ b',∑ j, (u i*star (v b)) *
        (PPTChoi.choi F (i,b) (j,b')*(u j*v b')) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b' _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem pencil_projector_hermitian (u : A→ℂ) : (pencilInputProjector u).IsHermitian := by
  ext i j
  simp [pencilInputProjector,Matrix.conjTranspose_apply,star_mul',mul_comm]

theorem pencil_choi_hermitian_action (X : Matrix (A×B) (A×B) ℂ)
    (H : X.IsHermitian) (M : Matrix A A ℂ) (hm : M.IsHermitian) :
    (mapFromChoi X M).IsHermitian := by
  ext b c
  simp only [Matrix.conjTranspose_apply,mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    star_sum,star_mul']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have mm := congrFun (congrFun hm i) j
  have xx := congrFun (congrFun H (i,b)) (j,c)
  change star (M j i)=M i j at mm
  change star (X (j,c) (i,b))=X (i,b) (j,c) at xx
  rw [mm,xx]

theorem pencil_hs_hermitian_trace (M N : Matrix B B ℂ) (h : M.IsHermitian) :
    hsPair M N=(M*N).trace := by
  simp only [hsPair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z=>z*N j i) (congrFun (congrFun h i) j)

section physical
variable {B₀ : Type} [Fintype B₀] [LinearOrder B₀]
variable {r s : ℕ}

theorem pencil_rectangular_R_action (e : Fin r⊕Fin s ≃ B₀)
    (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (M : Matrix (PencilInputPowerHist s) (PencilInputPowerHist s) ℂ) :
    pencilRectangularR e X M =
      pencilComplementHodge e*(pencilRectangularS s X M)ᵀ*(pencilComplementHodge e)ᴴ := by
  exact pencil_real_preCongruence_actual _ (pencil_rectangular_hodge_real e) _

/-- Original Choi product expectation through the two actual links. -/
theorem pencil_rectangular_choi_form_trace (e : Fin r⊕Fin s ≃ B₀)
    (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ) (ur : ∀ i,star (u i)=u i) :
    form (PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X)))
        (prodVec u v) (prodVec u v) =
      ((pencilRectangularS r X (pencilInputProjector u))*
        (pencilComplementHodge e*(pencilRectangularS s X (pencilInputProjector v))ᵀ*
          (pencilComplementHodge e)ᴴ)).trace := by
  classical
  let Rmap := pencilRectangularR e X
  have H : (Rmap (pencilInputProjector v)).IsHermitian := by
    have h := (pencil_rectangular_R_both_fixed e X pos L R).1.isHermitian
    have cs := pencil_choi_hermitian_action (PPTChoi.choi Rmap) h _ (pencil_projector_hermitian v)
    simpa only [pencil_mapFromChoi_original] using cs
  rw [pencil_product_form_choi_hs _ u v ur]
  change hsPair (pencilInputProjector v)
    (mapFromChoi (hsAdjointChoi (PPTChoi.choi Rmap))
      (pencilRectangularPhi r X (pencilInputProjector u))) = _
  rw [←mapFromChoi_hsAdjoint,pencil_mapFromChoi_original,pencil_hs_hermitian_trace _ _ H,
    Matrix.trace_mul_comm,pencil_rectangular_Phi_eq_S r X pos L R]
  change _ = _
  rw [show Rmap (pencilInputProjector v)=_ from pencil_rectangular_R_action e X _]

end physical
#print axioms pencil_rectangular_choi_form_trace
end
end LeanSuite.PPTSlot
