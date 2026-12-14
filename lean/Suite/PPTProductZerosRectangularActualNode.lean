import Suite.PPTProductZerosRectangularChoiTrace

namespace LeanSuite.PPTSlot
open Matrix
open LeanSuite.GlueV10 (form)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1900000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem pencil_rank_one_congruence (U : Matrix B A ℂ) (x : A→ℂ) :
    U*pencilInputProjector x*Uᴴ=pencilInputProjector (U*ᵥx) := by
  ext i j
  simp only [Matrix.mul_apply,pencilInputProjector,Matrix.of_apply,Matrix.conjTranspose_apply,
    Matrix.mulVec,dotProduct,star_sum,star_mul',Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

variable [LinearOrder B]

def pencilRectangularNode (n : ℕ) (x : Fin 3→ℂ) : PencilInputPowerHist n→ℂ :=
  pencilInputSymCoordinates n (pencilInputPureTensor x)

theorem pencil_rectangular_node_lift (n : ℕ) (x : Fin 3→ℂ) :
    (pencilInputSymInclusionC n)*ᵥpencilRectangularNode n x=pencilInputPureTensor x := by
  apply pencil_input_symmetric_span
  intro u v e
  rw [pencil_input_tensor_hist_monomial,pencil_input_tensor_hist_monomial,e]

theorem pencil_rectangular_node_real (n : ℕ) (x : Fin 3→ℂ) (real : ∀ i,star (x i)=x i)
    (u : PencilInputPowerHist n) :
    star (pencilRectangularNode n x u)=pencilRectangularNode n x u := by
  simp [pencilRectangularNode,pencilInputSymCoordinates,Complex.conj_ofReal,star_mul',pencilInputPureTensor,
    star_prod,real]

theorem pencil_mapFromChoi_tensor_rank_one (n : ℕ)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ) (x : Fin 3→ℂ) :
    mapFromChoi (partyTensorPower (fun _ : Fin n=>X))
      (pencilInputProjector (pencilInputPureTensor x)) =
      pencilRawTensor (mapFromChoi X (pencilInputProjector x)) (Fin n) := by
  classical
  ext i j
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,partyTensorPower,
    pencilInputProjector,pencilInputPureTensor,pencilRawTensor,star_prod,←Finset.prod_mul_distrib]
  simp only [Fintype.prod_sum]

theorem pencil_rectangular_S_on_actual_node (n : ℕ)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ) (x : Fin 3→ℂ) :
    pencilRectangularS n X (pencilInputProjector (pencilRectangularNode n x)) =
      (pencilAntisymInclusion B n)ᴴ *
        pencilRawTensor (mapFromChoi X (pencilInputProjector x)) (Fin n) *
        pencilAntisymInclusion B n := by
  classical
  have realU (u : Fin n→Fin 3) (a : PencilInputPowerHist n) :
      star (pencilInputSymInclusionC n u a)=pencilInputSymInclusionC n u a := Complex.conj_ofReal _
  unfold pencilRectangularS
  rw [pencil_compressed_map_action _ (pencilInputSymInclusionC n) _ realU
    (pencil_antisym_inclusion_real n),pencil_rank_one_congruence,
    pencil_rectangular_node_lift,pencil_mapFromChoi_tensor_rank_one]

theorem pencil_rectangular_form_zero_at_true_node {r s : ℕ} (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (x : Fin 3→ℂ) (y : B→ℂ) (real : ∀ i,star (x i)=x i)
    (yn : y≠0) (ker : X*ᵥprodVec x y=0) :
    let u := prodVec (pencilRectangularNode r x) (pencilRectangularNode s x)
    form (PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X))) u u=0 := by
  classical
  dsimp only
  rw [pencil_rectangular_choi_form_trace e X pos L R _ _ (pencil_rectangular_node_real r x real),
    pencil_rectangular_S_on_actual_node,pencil_rectangular_S_on_actual_node]
  exact pencil_actual_projected_trace_zero e X R x y real yn ker

#print axioms pencil_rectangular_S_on_actual_node
#print axioms pencil_rectangular_form_zero_at_true_node
end
end LeanSuite.PPTSlot
