import Suite.GlueV11Marginal
import Suite.GlueV11Normalize

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem pullback_form (X : Matrix J J ℂ) (E : Matrix J K ℂ) (v : K → ℂ) :
    form (Eᴴ*X*E) v v = form X (E *ᵥ v) (E *ᵥ v) := by
  simp only [form,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

noncomputable def coordinateSlice (f : K → J) : Matrix J K ℂ := (1 : Matrix J J ℂ).submatrix id f

theorem coordinateSlice_compress (X : Matrix J J ℂ) (f : K → J) :
    (coordinateSlice f)ᴴ * X * coordinateSlice f = X.submatrix f f := by
  unfold coordinateSlice
  conv_rhs => rw [(by simp : X = 1*X*1), Matrix.submatrix_mul (he₂ := Function.bijective_id),
    Matrix.submatrix_mul (he₂ := Function.bijective_id), Matrix.submatrix_id_id]
  simp [Matrix.conjTranspose_submatrix]

theorem coordinateSlice_apply (f : K → J) (v : K → ℂ) (i : J) :
    (coordinateSlice f *ᵥ v) i = ∑ j : K, (if i=f j then (1:ℂ) else 0)*v j := by
  simp only [Matrix.mulVec,dotProduct,coordinateSlice,Matrix.submatrix_apply,id_eq,Matrix.one_apply]

theorem form_sum_matrix {D : Type} (s : Finset D) (T : D → Matrix J J ℂ)
    (v : J → ℂ) : form (∑ a ∈ s, T a) v v = ∑ a ∈ s, form (T a) v v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert d s hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,← ih]
    simp only [form,Matrix.add_mulVec, dotProduct_add]

end generic

section product
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
local notation "M" => Matrix (J × K) (J × K) ℂ

noncomputable def leftSlice (b : K) := coordinateSlice (fun a : J => (a,b))
noncomputable def rightSlice (a : J) := coordinateSlice (fun b : K => (a,b))

theorem leftSlice_product (v : J → ℂ) (b : K) (p : J × K) :
    (leftSlice b *ᵥ v) p = v p.1 * (Pi.single b 1 : K → ℂ) p.2 := by
  classical
  rcases p with ⟨i,k⟩
  rw [leftSlice,coordinateSlice_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : k=b
    · subst k; simp
    · simp [Prod.mk.injEq,h,Pi.single_apply,Ne.symm h]
  · intro j _ hj
    simp [Prod.mk.injEq,hj,Ne.symm hj]
  · simp

theorem rightSlice_product (w : K → ℂ) (a : J) (p : J × K) :
    (rightSlice a *ᵥ w) p = (Pi.single a 1 : J → ℂ) p.1 * w p.2 := by
  classical
  rcases p with ⟨i,k⟩
  rw [rightSlice,coordinateSlice_apply]
  rw [Finset.sum_eq_single k]
  · by_cases h : i=a
    · subst i; simp
    · simp [Prod.mk.injEq,h,Pi.single_apply,Ne.symm h]
  · intro j _ hj
    simp [Prod.mk.injEq,hj,Ne.symm hj]
  · simp

theorem marginalL_form (X : M) (v : J → ℂ) :
    form (marginalL X) v v = ∑ b : K, form X (leftSlice b *ᵥ v) (leftSlice b *ᵥ v) := by
  have h : marginalL X = ∑ b : K, X.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext a c; simp [marginalL,Matrix.sum_apply]
  rw [h,form_sum_matrix]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← coordinateSlice_compress]
  exact pullback_form _ _ _

theorem marginalR_form (X : M) (v : K → ℂ) :
    form (marginalR X) v v = ∑ a : J, form X (rightSlice a *ᵥ v) (rightSlice a *ᵥ v) := by
  have h : marginalR X = ∑ a : J, X.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext a c; simp [marginalR,Matrix.sum_apply]
  rw [h,form_sum_matrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← coordinateSlice_compress]
  exact pullback_form _ _ _

theorem marginalL_kernel_iff {X : M} (hX : X.PosSemidef) (v : J → ℂ) :
    marginalL X *ᵥ v = 0 ↔ ∀ b : K, X *ᵥ (leftSlice b *ᵥ v) = 0 := by
  rw [← (marginalL_psd hX).dotProduct_mulVec_zero_iff]
  change form (marginalL X) v v = 0 ↔ _
  rw [marginalL_form]
  constructor
  · intro h b
    have e := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset K)) => hX.2 (leftSlice k *ᵥ v)) (Finset.mem_univ b)
    change form X (leftSlice b *ᵥ v) (leftSlice b *ᵥ v) ≤
      (∑ k : K, form X (leftSlice k *ᵥ v) (leftSlice k *ᵥ v)) at e
    rw [h] at e
    exact (hX.dotProduct_mulVec_zero_iff _).mp (le_antisymm e (hX.2 _))
  · intro h
    exact Finset.sum_eq_zero fun b _ => (hX.dotProduct_mulVec_zero_iff _).mpr (h b)

theorem marginalR_kernel_iff {X : M} (hX : X.PosSemidef) (v : K → ℂ) :
    marginalR X *ᵥ v = 0 ↔ ∀ a : J, X *ᵥ (rightSlice a *ᵥ v) = 0 := by
  rw [← (marginalR_psd hX).dotProduct_mulVec_zero_iff]
  change form (marginalR X) v v = 0 ↔ _
  rw [marginalR_form]
  constructor
  · intro h a
    have e := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset J)) => hX.2 (rightSlice k *ᵥ v)) (Finset.mem_univ a)
    change form X (rightSlice a *ᵥ v) (rightSlice a *ᵥ v) ≤
      (∑ k : J, form X (rightSlice k *ᵥ v) (rightSlice k *ᵥ v)) at e
    rw [h] at e
    exact (hX.dotProduct_mulVec_zero_iff _).mp (le_antisymm e (hX.2 _))
  · intro h
    exact Finset.sum_eq_zero fun a _ => (hX.dotProduct_mulVec_zero_iff _).mpr (h a)

#print axioms marginalL_kernel_iff
#print axioms marginalR_kernel_iff
end product
end LeanSuite.GlueV10
