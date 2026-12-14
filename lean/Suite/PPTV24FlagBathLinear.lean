import Suite.PPTV23HSBlock
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
local notation "L" A => (Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
local notation "S" => A⊕B

def flagBathEntries (G : L A) (H : L B) (w : ℂ) (X : M S) : M S :=
  fun i j => match i,j with
    | .inl a,.inl a' => G (X.submatrix Sum.inl Sum.inl) a a'
    | .inr b,.inr b' => H (X.submatrix Sum.inr Sum.inr) b b'
    | .inl a,.inr b => w*X (.inl a) (.inr b)
    | .inr b,.inl a => w*X (.inr b) (.inl a)

def flagBathMap (G : L A) (H : L B) (w : ℂ) : L S where
  toFun := flagBathEntries G H w
  map_add' X Y := by
    ext i j
    cases i <;> cases j <;> simp [flagBathEntries,Matrix.submatrix_add,mul_add]
  map_smul' c X := by
    ext i j
    cases i <;> cases j <;> simp [flagBathEntries,Matrix.submatrix_smul,Matrix.smul_apply,smul_eq_mul,mul_left_comm]

theorem flagBathMap_apply (G : L A) (H : L B) (w : ℂ) (X : M S) :
    flagBathMap G H w X=flagBathEntries G H w X := rfl

theorem flagBathMap_left (G : L A) (H : L B) (w : ℂ) (X : M S) :
    (flagBathMap G H w X).submatrix Sum.inl Sum.inl=G (X.submatrix Sum.inl Sum.inl) := rfl
theorem flagBathMap_right (G : L A) (H : L B) (w : ℂ) (X : M S) :
    (flagBathMap G H w X).submatrix Sum.inr Sum.inr=H (X.submatrix Sum.inr Sum.inr) := rfl

theorem flagBathMap_comp (G G' : L A) (H H' : L B) (w w' : ℂ) :
    flagBathMap (G.comp G') (H.comp H') (w*w')=(flagBathMap G H w).comp (flagBathMap G' H' w') := by
  ext X i j
  cases i <;> cases j <;>
    simp only [LinearMap.comp_apply,flagBathMap_apply,flagBathEntries,flagBathMap,LinearMap.coe_mk,AddHom.coe_mk]
  all_goals first | rfl | ring

theorem flagBathMap_id :
    flagBathMap (LinearMap.id : L A) (LinearMap.id : L B) 1=LinearMap.id := by
  ext X i j
  cases i <;> cases j <;> simp [flagBathMap_apply,flagBathEntries,Matrix.submatrix_apply]

theorem flagBathMap_unital (G : L A) (H : L B) (w : ℂ) (g : G 1=1) (h : H 1=1) :
    flagBathMap G H w 1=1 := by
  have a : (1:M S).submatrix Sum.inl Sum.inl=1 := by ext i j; simp [Matrix.one_apply]
  have b : (1:M S).submatrix Sum.inr Sum.inr=1 := by ext i j; simp [Matrix.one_apply]
  ext i j
  cases i <;> cases j <;> simp [flagBathMap_apply,flagBathEntries,a,b,g,h,Matrix.one_apply]

theorem flagBathMap_trace (G : L A) (H : L B) (w : ℂ)
    (g : ∀ X,(G X).trace=X.trace) (h : ∀ X,(H X).trace=X.trace) (X : M S) :
    (flagBathMap G H w X).trace=X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,flagBathMap_apply,flagBathEntries]
  change (G (X.submatrix Sum.inl Sum.inl)).trace+(H (X.submatrix Sum.inr Sum.inr)).trace=
    (X.submatrix Sum.inl Sum.inl).trace+(X.submatrix Sum.inr Sum.inr).trace
  rw [g,h]

theorem flagBathMap_HS (G : L A) (H : L B) (w : ℝ)
    (g : HSSelfAdjoint G) (h : HSSelfAdjoint H) :
    HSSelfAdjoint (flagBathMap G H w) := by
  intro X Y
  simp only [hsPair,Fintype.sum_sum_type,flagBathMap_apply,flagBathEntries,Complex.star_def,map_mul,Complex.conj_ofReal]
  have ea := g (X.submatrix Sum.inl Sum.inl) (Y.submatrix Sum.inl Sum.inl)
  have eb := h (X.submatrix Sum.inr Sum.inr) (Y.submatrix Sum.inr Sum.inr)
  simp only [hsPair,Matrix.submatrix_apply,Complex.star_def] at ea eb
  simp_rw [Finset.sum_add_distrib,ea,eb]
  simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms flagBathMap_comp
#print axioms flagBathMap_HS
end
end LeanSuite.PPTSlot
