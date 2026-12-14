import Suite.PPTProductZerosExteriorVolumeSandwich

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {B : Type} [Fintype B] [LinearOrder B]

/-- Matrix of the rth compound in the normalized ascending exterior
basis. Its entries are the true minors, without extra factorial. -/
def pencilCompound (r : ℕ) (A : Matrix B B ℂ) :
    Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ :=
  Matrix.of fun S T => (A.submatrix (pencilWedgeSorted S) (pencilWedgeSorted T)).det

private theorem pencil_raw_picker_entry (r : ℕ) (A : Matrix B B ℂ) (u : Fin r→B)
    (p : PencilWedgeIndex B r × Equiv.Perm (Fin r)) :
    (pencilRawTensor A (Fin r)*pencilTuplePicker B r) u p =
      ∏ k, A (u k) (pencilWedgeTuple p k) := by
  classical
  simp only [Matrix.mul_apply,pencilRawTensor,pencilTuplePicker,Matrix.of_apply]
  rw [Finset.sum_eq_single (pencilWedgeTuple p)]
  · simp
  · intro v _ h; simp [h]
  · simp

private theorem pencil_weight_of_sign {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    pencilWedgeWeight σ = ((Real.sqrt (r.factorial:ℝ):ℝ):ℂ)⁻¹*pencilPermSign σ := by
  simp [pencilWedgeWeight,pencilPermSign,div_eq_mul_inv,mul_comm]

theorem pencil_raw_antisym_det_entry (r : ℕ) (A : Matrix B B ℂ)
    (u : Fin r→B) (S : PencilWedgeIndex B r) :
    (pencilRawTensor A (Fin r)*pencilAntisymInclusion B r) u S =
      ((Real.sqrt (r.factorial:ℝ):ℝ):ℂ)⁻¹ * (A.submatrix u (pencilWedgeSorted S)).det := by
  classical
  unfold pencilAntisymInclusion
  rw [←Matrix.mul_assoc]
  simp only [Matrix.mul_apply,pencilTupleSignMatrix,Matrix.of_apply,Fintype.sum_prod_type]
  -- The inner matrix sum was expanded together with the outer one.
  have inner (p : PencilWedgeIndex B r × Equiv.Perm (Fin r)) :
      (∑ v : Fin r→B, pencilRawTensor A (Fin r) u v * pencilTuplePicker B r v p) =
        ∏ k, A (u k) (pencilWedgeTuple p k) := pencil_raw_picker_entry r A u p
  simp_rw [inner]
  rw [Finset.sum_eq_single S]
  · have E (σ : Equiv.Perm (Fin r)) :
        (∏ k, A (u k) (pencilWedgeTuple (S,σ) k))*pencilWedgeWeight σ =
          ((Real.sqrt (r.factorial:ℝ):ℝ):ℂ)⁻¹ *
            (pencilPermSign σ*∏ k, A (u k) (pencilWedgeSorted S (σ k))) := by
      rw [pencil_weight_of_sign]
      change (∏ k, A (u k) (pencilWedgeSorted S (σ k)))*_ = _
      ring
    simp only [if_true,if_pos rfl,E]
    rw [←Finset.mul_sum,←Matrix.det_transpose (A.submatrix u (pencilWedgeSorted S)),
      Matrix.det_apply']
    rfl
  · intro T _ h; simp [h]
  · simp

theorem pencil_wedge_tuple_exists {r : ℕ} (u : Fin r→B) (inj : Function.Injective u) :
    ∃ S : PencilWedgeIndex B r, ∃ σ : Equiv.Perm (Fin r), pencilWedgeTuple (S,σ)=u := by
  classical
  let U : Finset B := Finset.univ.image u
  have card : U.card=r := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  let S : PencilWedgeIndex B r := ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩⟩
  let E := U.orderIsoOfFin card
  let f (i : Fin r) : Fin r := E.symm ⟨u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have fi : Function.Injective f := by
    intro i j e
    apply inj
    exact congrArg Subtype.val (E.symm.injective e)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  refine ⟨S,σ,?_⟩
  funext i
  change (↑(E (E.symm ⟨u i,_⟩)) : B)=u i
  rw [E.apply_symm_apply]

theorem pencil_antisym_inclusion_zero_of_repeated {r : ℕ} (u : Fin r→B)
    (h : ¬Function.Injective u) (S : PencilWedgeIndex B r) :
    pencilAntisymInclusion B r u S=0 := by
  classical
  simp only [pencilAntisymInclusion,Matrix.mul_apply,pencilTuplePicker,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro p _
  have n : u≠pencilWedgeTuple p := by
    intro eq
    apply h
    rw [eq]
    exact (pencilWedgeSorted p.1).injective.comp p.2.injective
  simp [n]

/-- The true raw tensor action preserves the normalized exterior
subspace, with the literal compound matrix as its induced map. -/
theorem pencil_antisym_tensor_intertwines (r : ℕ) (A : Matrix B B ℂ) :
    pencilRawTensor A (Fin r)*pencilAntisymInclusion B r =
      pencilAntisymInclusion B r*pencilCompound r A := by
  classical
  ext u S
  by_cases inj : Function.Injective u
  · obtain ⟨T,σ,e⟩ := pencil_wedge_tuple_exists u inj
    rw [←e,pencil_raw_antisym_det_entry]
    have E : (A.submatrix (pencilWedgeTuple (T,σ)) (pencilWedgeSorted S)).det =
        pencilPermSign σ*pencilCompound r A T S := by
      change ((A.submatrix (pencilWedgeSorted T) (pencilWedgeSorted S)).submatrix σ id).det = _
      rw [Matrix.det_permute]
      rfl
    rw [E,Matrix.mul_apply]
    simp_rw [pencil_antisym_inclusion_tuple_entry]
    rw [Finset.sum_eq_single T]
    · simp [pencil_weight_of_sign,mul_assoc]
    · intro U _ h; simp [Ne.symm h]
    · simp
  · rw [pencil_raw_antisym_det_entry]
    have z : (A.submatrix u (pencilWedgeSorted S)).det=0 := by
      simp only [Function.Injective,not_forall] at inj
      obtain ⟨i,j,e,ne⟩ := inj
      apply Matrix.det_zero_of_row_eq ne
      funext k
      simp only [Matrix.submatrix_apply,e]
    rw [z,mul_zero,Matrix.mul_apply]
    symm
    exact Finset.sum_eq_zero fun T _=>by rw [pencil_antisym_inclusion_zero_of_repeated u inj T,zero_mul]

theorem pencil_antisym_projected_action (r : ℕ) (A : Matrix B B ℂ) :
    (pencilAntisymInclusion B r)ᴴ*pencilRawTensor A (Fin r)*pencilAntisymInclusion B r =
      pencilCompound r A := by
  rw [Matrix.mul_assoc,pencil_antisym_tensor_intertwines,←Matrix.mul_assoc,
    pencil_antisym_inclusion_isometry,Matrix.one_mul]

#print axioms pencil_antisym_tensor_intertwines
#print axioms pencil_antisym_projected_action
end
end LeanSuite.PPTSlot
