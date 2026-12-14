import Suite.GlueV13RatAxis
import Suite.GlueV13RatShift
import Suite.GlueV12FullTransport
import Suite.GlueV12RectEmbed

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
local notation "cq" => Rat.castHom ℂ

variable {J K J' K' : Type} [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

def localCongrRat (A : Matrix J' J ℚ) (B : Matrix K' K ℚ)
    (X : Matrix (J × K) (J × K) ℚ) : Matrix (J' × K') (J' × K') ℚ :=
  (A ⊗ₖ B)*X*(A ⊗ₖ B)ᵀ

theorem rat_cast_kronecker (A : Matrix J' J ℚ) (B : Matrix K' K ℚ) :
    (A ⊗ₖ B).map cq = (A.map cq) ⊗ₖ (B.map cq) := by
  ext x y
  simp [Matrix.kroneckerMap_apply,Matrix.map_apply,map_mul]

theorem rat_cast_congr (A : Matrix J' J ℚ) (B : Matrix K' K ℚ)
    (X : Matrix (J×K) (J×K) ℚ) :
    (localCongrRat A B X).map cq = localCongr (A.map cq) (B.map cq) (X.map cq) := by
  rw [localCongrRat,Matrix.map_mul,Matrix.map_mul,rational_cast_transpose,rat_cast_kronecker]
  rfl

def embeddingRat (e : J ↪ J') : Matrix J' J ℚ := fun i j => if i=e j then 1 else 0

theorem rat_cast_emb (e : J ↪ J') : (embeddingRat e).map cq = embeddingMatrix e := by
  ext i j
  by_cases h : i=e j <;> simp [embeddingRat,embeddingMatrix,h,Matrix.map_apply]

theorem rat_cast_inverse (A C : Matrix J J ℚ) (h : A*C=1) : A.map cq*C.map cq=1 := by
  rw [← Matrix.map_mul,h]
  exact Matrix.map_one cq (map_zero cq) (map_one cq)

theorem rat_cast_coordinate (A : Matrix J J ℚ) (u : J → ℚ) (j : J)
    (h : A*ᵥu=Pi.single j 1) :
    A.map cq *ᵥ (fun k => (u k:ℂ)) = Pi.single j 1 := by
  funext k
  have e := congrArg cq (congrFun h k)
  change cq (∑ i, A k i*u i) = cq ((Pi.single j 1 : J→ℚ) k) at e
  rw [map_sum] at e
  have hs : cq ((Pi.single j 1 : J→ℚ) k) = (Pi.single j 1 : J→ℂ) k := by
    by_cases h : k=j
    · subst k; simp
    · simp [Pi.single_apply,h,Ne.symm h]
  rw [hs] at e
  simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_mul,Rat.coe_castHom] using e

/-- Exact rational placement of arbitrary rational product factors,
preserving both complex PPT extremality and full local ranks. -/
theorem rat_place_product (X : Matrix (J × K) (J × K) ℚ)
    (hX : (X.map cq).PosSemidef) (hT : (localPT (X.map cq)).PosSemidef)
    (hE : localExtreme (X.map cq)) (hL : (marginalL (X.map cq)).PosDef) (hR : (marginalR (X.map cq)).PosDef)
    (u : J → ℚ) (v : K → ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : tensorVec (fun k => (u k:ℂ)) (fun k => (v k:ℂ)) ∈ LinearMap.range (X.map cq).mulVecLin)
    (j : J) (k : K) :
    ∃ Y : Matrix (J × K) (J × K) ℚ,
      let Z := Y.map cq
      Z.PosSemidef ∧ (localPT Z).PosSemidef ∧ localExtreme Z ∧
      Z.rank = (X.map cq).rank ∧ (localPT Z).rank = (localPT (X.map cq)).rank ∧
      (marginalL Z).PosDef ∧ (marginalR Z).PosDef ∧ Pi.single (j,k) 1 ∈ LinearMap.range Z.mulVecLin := by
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
  refine ⟨localCongrRat A B X,?_⟩
  dsimp only
  rw [rat_cast_congr]
  exact ⟨pz,pzt,ez,localCongr_rank C D Ci Di p2 p4 _,localCongr_pt_rank C D Ci Di p2 p4 _,hl,hr,hd⟩

#print axioms rat_place_product
end LeanSuite.GlueV10
