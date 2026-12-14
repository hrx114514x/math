import Suite.GlueV13RatPlace
import Suite.GlueV14GlueInfinite

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
local notation "cq" => Rat.castHom ℂ

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem rat_place_product_infinite (X : Matrix (J × K) (J × K) ℚ)
    (hX : (X.map cq).PosSemidef) (hT : (localPT (X.map cq)).PosSemidef)
    (hE : localExtreme (X.map cq)) (hL : (marginalL (X.map cq)).PosDef) (hR : (marginalR (X.map cq)).PosDef)
    (u : J → ℚ) (v : K → ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : tensorVec (fun k => (u k:ℂ)) (fun k => (v k:ℂ)) ∈ LinearMap.range (X.map cq).mulVecLin)
    (hInf : (tensorDirections (localPT (X.map cq))).Infinite)
    (j : J) (k : K) :
    ∃ Y : Matrix (J × K) (J × K) ℚ,
      let Z := Y.map cq
      Z.PosSemidef ∧ (localPT Z).PosSemidef ∧ localExtreme Z ∧
      Z.rank = (X.map cq).rank ∧ (localPT Z).rank = (localPT (X.map cq)).rank ∧
      (marginalL Z).PosDef ∧ (marginalR Z).PosDef ∧ Pi.single (j,k) 1 ∈ LinearMap.range Z.mulVecLin ∧
      (tensorDirections (localPT Z)).Infinite := by
  obtain ⟨A,Ai,h1,h2,hu'⟩ := rat_vector_to_coordinate_axis u hu j
  obtain ⟨B,Bi,h3,h4,hv'⟩ := rat_vector_to_coordinate_axis v hv k
  let C := A.map cq
  let Ci := Ai.map cq
  let D := B.map cq
  let Di := Bi.map cq
  have p1 : C*Ci=1 := rat_cast_inverse _ _ h1
  have p2 : Ci*C=1 := rat_cast_inverse _ _ h2
  have p3 : D*Di=1 := rat_cast_inverse _ _ h3
  have p4 : Di*D=1 := rat_cast_inverse _ _ h4
  let Z := localCongr C D (X.map cq)
  obtain ⟨pz,pzt⟩ := localCongr_ppt C D hX hT
  have ez := localCongr_extreme C D Ci Di p2 p4 _ hE
  have hl := localCongr_full_marginalL hX hL C Ci D Di p1 p4
  have hr := localCongr_full_marginalR hX hR C Ci D Di p2 p3
  have hd := localCongr_product_range C D Ci Di p2 p4 _ hp
  rw [kron_on_product,show C *ᵥ _ = _ from rat_cast_coordinate A u j hu',
    show D *ᵥ _ = _ from rat_cast_coordinate B v k hv',tensor_coordinate_axes] at hd
  have hInfZ := localCongr_pt_infinite C D Ci Di p2 p4 (X.map cq) hInf
  refine ⟨localCongrRat A B X,?_⟩
  dsimp only
  rw [rat_cast_congr]
  exact ⟨pz,pzt,ez,localCongr_rank C D Ci Di p2 p4 _,localCongr_pt_rank C D Ci Di p2 p4 _,hl,hr,hd,hInfZ⟩

#print axioms rat_place_product_infinite
end LeanSuite.GlueV10
