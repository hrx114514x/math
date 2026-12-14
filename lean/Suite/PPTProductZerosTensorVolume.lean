import Suite.PPTV24GrowingSeedActualFullSpark
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {B I J : Type} [Fintype B] [Fintype I] [Fintype J] [DecidableEq B] [DecidableEq I] [DecidableEq J]

/-- Fully expanded determinant composition before merging all repeated
tuples. This is the uncompressed tensor-coordinate form of the wedge
volume under a common matrix. -/
theorem pencil_det_all_column_tuples (A C : Matrix B B ℂ) :
    (A*C).det = ∑ f : B→B, (A.submatrix id f).det * ∏ k, C (f k) k := by
  classical
  calc
    (A*C).det = ∑ f : B→B, ∑ σ : Equiv.Perm B,
        (Equiv.Perm.sign σ : ℂ) * ∏ k, A (σ k) (f k) * C (f k) k := by
      simp only [Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,
        Finset.mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq,Finset.prod_mul_distrib,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring

def pencilRawTensor (A : Matrix B B ℂ) (T : Type) [Fintype T] :
    Matrix (T→B) (T→B) ℂ :=
  Matrix.of fun u v => ∏ i, A (u i) (v i)

def pencilJoinTensorLabels (e : I⊕J ≃ B) : ((I→B) × (J→B)) ≃ (B→B) :=
  (Equiv.sumArrowEquivProdArrow I J B).symm.trans (Equiv.arrowCongr e (Equiv.refl B))

def pencilTensorVolume (e : I⊕J ≃ B) : Matrix (I→B) (J→B) ℂ :=
  Matrix.of fun u v => ((1:Matrix B B ℂ).submatrix id (pencilJoinTensorLabels e (u,v))).det

private theorem pencil_join_labels_left (e : I⊕J ≃ B) (u : I→B) (v : J→B) (i : I) :
    pencilJoinTensorLabels e (u,v) (e (Sum.inl i)) = u i := by
  simp [pencilJoinTensorLabels,Equiv.arrowCongr]

private theorem pencil_join_labels_right (e : I⊕J ≃ B) (u : I→B) (v : J→B) (j : J) :
    pencilJoinTensorLabels e (u,v) (e (Sum.inr j)) = v j := by
  simp [pencilJoinTensorLabels,Equiv.arrowCongr]

/-- Volume pairing of two raw tensor powers of the same map. Its
entry is the literal determinant of the joined images of columns. -/
theorem pencil_tensor_volume_columns (e : I⊕J ≃ B) (A : Matrix B B ℂ)
    (i : I→B) (j : J→B) :
    ((pencilRawTensor A I)ᵀ*pencilTensorVolume e*pencilRawTensor A J) i j =
      (A*((1:Matrix B B ℂ).submatrix id (pencilJoinTensorLabels e (i,j)))).det := by
  classical
  let merge := pencilJoinTensorLabels e
  let g := merge (i,j)
  let C : Matrix B B ℂ := (1:Matrix B B ℂ).submatrix id g
  -- Apply the all-tuples formula to the joined-column matrix itself.
  have sub : A*C=A.submatrix id g := by
    ext r k
    simp only [Matrix.mul_apply,C,Matrix.submatrix_apply,id_eq,Matrix.one_apply]
    rw [Finset.sum_eq_single (g k)]
    · simp
    · intro u _ hu; simp [hu]
    · simp
  have L : (A.submatrix id g).det =
      ∑ w : B→B, ((1:Matrix B B ℂ).submatrix id w).det * ∏ k, A (w k) (g k) := by
    have H := pencil_det_all_column_tuples (1:Matrix B B ℂ) (A.submatrix id g)
    simpa using H
  change _ = (A*C).det
  rw [sub,L]
  let f (w : B→B) := ((1:Matrix B B ℂ).submatrix id w).det * ∏ k, A (w k) (g k)
  change _ = ∑ w : B→B,f w
  rw [← Equiv.sum_comp merge f,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pencilRawTensor,pencilTensorVolume,
    Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have P : (∏ k, A (merge (u,v) k) (g k)) =
      (∏ k : I, A (u k) (i k)) * (∏ k : J, A (v k) (j k)) := by
    rw [← Equiv.prod_comp e (fun k=>A (merge (u,v) k) (g k)), Fintype.prod_sum_type]
    simp only [Function.comp_apply,merge,g,pencil_join_labels_left,pencil_join_labels_right]
  simp only [f,P,merge]
  ring

theorem pencil_singular_tensor_volume_zero (e : I⊕J ≃ B) (A : Matrix B B ℂ)
    (singular : A.det=0) :
    (pencilRawTensor A I)ᵀ*pencilTensorVolume e*pencilRawTensor A J=0 := by
  ext i j
  rw [pencil_tensor_volume_columns,Matrix.det_mul,singular,zero_mul,Matrix.zero_apply]

/-- The tensor volume matrix vanishes unless the joined tuple is
injective. For a complementary tuple its entry is the exact original
permutation sign, with no proportionality convention. -/
theorem pencil_tensor_volume_of_bijective (e : I⊕J ≃ B) (u : I→B) (v : J→B)
    (h : Function.Bijective (pencilJoinTensorLabels e (u,v))) :
    pencilTensorVolume e u v =
      ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ):ℂ) := by
  change ((1:Matrix B B ℂ).submatrix id ((Equiv.ofBijective _ h : Equiv.Perm B) : B→B)).det = _
  rw [Matrix.det_permute',Matrix.det_one,mul_one]

theorem pencil_tensor_volume_of_repeated (e : I⊕J ≃ B) (u : I→B) (v : J→B)
    (h : ¬Function.Injective (pencilJoinTensorLabels e (u,v))) :
    pencilTensorVolume e u v=0 := by
  classical
  simp only [Function.Injective,not_forall] at h
  obtain ⟨i,j,same,ne⟩ := h
  apply Matrix.det_zero_of_column_eq ne
  intro k
  change (1:Matrix B B ℂ) k (pencilJoinTensorLabels e (u,v) i) =
    (1:Matrix B B ℂ) k (pencilJoinTensorLabels e (u,v) j)
  rw [same]

#print axioms pencil_tensor_volume_of_bijective
#print axioms pencil_tensor_volume_of_repeated
#print axioms pencil_tensor_volume_columns
#print axioms pencil_singular_tensor_volume_zero
end
end LeanSuite.PPTSlot
