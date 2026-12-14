import Suite.PPTActivationEncodingScore
import Suite.PPTActivationActualRepresentedSeed
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationRepresented (jointLocalChoi swapParties_outputPT_psd)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {K Q X Y A B : Type} [Fintype K] [Fintype Q] [DecidableEq Q] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

theorem exact_local_two_sided_Choi_composition
    (L : Matrix (A×X) (A×X) ℂ) (H : Matrix (B×Y) (B×Y) ℂ)
    (C : Matrix (A×B) (A×B) ℂ) :
    mapFromChoi (jointLocalChoi L H) C =
      PPTChoi.choi ((mapFromChoi H).comp ((mapFromChoi C).comp (mapFromChoi (swapParties L)))) := by
  rw [entryContract_from_Choi,choi_prepend_actual,choi_mapFromChoi]
  ext i j
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply, Fintype.sum_prod_type, jointLocalChoi,
    entryContract,swapParties,Matrix.submatrix_apply,Prod.swap_prod_mk,Finset.sum_mul]
  conv_rhs =>
    enter [2,b]
    rw [Finset.sum_comm]
    enter [2,a]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem map_star_eq_transpose_of_hermitian {D : Type} (M : Matrix D D ℂ) (h : M.IsHermitian) :
    M.map star=Mᵀ := by
  ext i j
  exact congrFun (congrFun h.eq j) i

theorem outer_encoded_choi_factorizations_PPT
    (u : Q→K→ℝ) (xlab : X→Q) (ylab : Y→Q)
    (P : X→Matrix A A ℂ) (U : Y→Matrix B B ℂ)
    (hP : ∀ x,(P x).IsHermitian) (hU : ∀ y,(U y).IsHermitian)
    (pC : ∀ x x',encodingRealGram u (xlab x) (xlab x')≠0 → P x*P x'=P x'*P x)
    (uC : ∀ y y',encodingRealGram u (ylab y) (ylab y')≠0 → U y*U y'=U y'*U y)
    (C : Matrix (A×B) (A×B) ℂ) :
    ∃ F : Matrix X X ℂ→ₗ[ℂ] Matrix A A ℂ,
    ∃ G : Matrix B B ℂ→ₗ[ℂ] Matrix Y Y ℂ,
      PPTActivationRepresented.PPTChoiPositive (PPTChoi.choi F) ∧
      PPTActivationRepresented.PPTChoiPositive (PPTChoi.choi G) ∧
      outerEncodingOutput u xlab ylab P U C =
        PPTChoi.choi (G.comp ((mapFromChoi C).comp F)) := by
  let PA := outerEncodingChoi u xlab P
  let PB := outerEncodingChoi u ylab U
  let L := hsAdjointChoi PA
  let R := hsAdjointChoi PB
  have Fp := outer_encoding_map_PPT u xlab P hP pC
  have Gp := outer_encoding_map_PPT u ylab U hU uC
  dsimp only at Fp Gp
  rw [choi_mapFromChoi] at Fp Gp
  have pp : (swapParties PA).PosSemidef := swapParties_psd _ Fp.1
  have rp : (swapParties PB).PosSemidef := swapParties_psd _ Gp.1
  have eL : L=(swapParties PA)ᵀ := map_star_eq_transpose_of_hermitian _ pp.1
  have eR : R=(swapParties PB)ᵀ := map_star_eq_transpose_of_hermitian _ rp.1
  have ptT {D E : Type} (J : Matrix (D×E) (D×E) ℂ) :
      ptWord Jᵀ=(ptWord J)ᵀ := rfl
  have pPT : (ptWord L).PosSemidef := by
    rw [eL,ptT]
    exact (swapParties_outputPT_psd _ Fp.2.2).transpose
  have rPT : (ptWord R).PosSemidef := by
    rw [eR,ptT]
    exact (swapParties_outputPT_psd _ Gp.2.2).transpose
  have pL : L.PosSemidef := eL ▸ pp.transpose
  have pR : R.PosSemidef := eR ▸ rp.transpose
  refine ⟨mapFromChoi (swapParties L),mapFromChoi R,?_,?_,?_⟩
  · rw [choi_mapFromChoi]
    exact ⟨swapParties_psd _ pL,swapParties_outputPT_psd _ pPT⟩
  · rw [choi_mapFromChoi]
    exact ⟨pR,rPT⟩
  · exact exact_local_two_sided_Choi_composition L R C

#print axioms exact_local_two_sided_Choi_composition
#print axioms outer_encoded_choi_factorizations_PPT
end
end PPTActivationEncoding
