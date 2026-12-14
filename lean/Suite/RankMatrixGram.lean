import Suite.RankGram
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix BigOperators ComplexOrder
namespace PPTRank
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Partial transpose on the first tensor factor in the chosen product basis. -/
def partialFirst (M : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun i j => M (j.1, i.2) (i.1, j.2)

/-- View a column as an element of finite-dimensional complex Euclidean space. -/
noncomputable def euclideanColumn (M : Matrix (A × B) (A × B) ℂ)
    (j : A × B) : EuclideanSpace ℂ (A × B) :=
  (EuclideanSpace.equiv (A × B) ℂ).symm fun i => M i j

theorem inner_euclideanColumn (M : Matrix (A × B) (A × B) ℂ)
    (i j : A × B) : inner (𝕜 := ℂ) (euclideanColumn M i) (euclideanColumn M j) =
      (Mᴴ * M) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [euclideanColumn, RCLike.inner_apply, mul_comm]

/-- The PSD Gram factorizations of a PPT matrix satisfy the crossed identity
on every pair of standard product basis vectors. -/
theorem ppt_has_crossed_columns (M : Matrix (A × B) (A × B) ℂ)
    (hM : M.PosSemidef) (hP : (partialFirst M).PosSemidef) :
    ∃ (C Cp : Matrix (A × B) (A × B) ℂ),
      M = Cᴴ * C ∧ partialFirst M = Cpᴴ * Cp ∧
        CrossGram (fun a b => euclideanColumn C (a,b))
          (fun a b => euclideanColumn Cp (a,b)) := by
  obtain ⟨C,hC⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hM
  obtain ⟨Cp,hCp⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hP
  refine ⟨C, Cp, hC, hCp, ?_⟩
  intro x z y w
  rw [inner_euclideanColumn, inner_euclideanColumn, ← hC, ← hCp]
  rfl

/-- Bilinear contraction of a Gram column family against product coefficients. -/
noncomputable def contract (C : A → B → EuclideanSpace ℂ (A × B))
    (x : A → ℂ) (y : B → ℂ) : EuclideanSpace ℂ (A × B) :=
  ∑ i : A × B, (x i.1 * y i.2) • C i.1 i.2

/-- First-factor conjugation extends the standard basis identity to arbitrary
product vectors. -/
theorem crossGram_contract {C Cp : A → B → EuclideanSpace ℂ (A × B)}
    (h : CrossGram C Cp) :
    CrossGram (contract C) (fun x y => contract Cp (fun i => star (x i)) y) := by
  unfold CrossGram at h ⊢
  intro x z y w
  unfold contract
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul, starRingEnd_apply, star_star, h]
  simp_rw [← Fintype.sum_prod_type']
  let e : ((A × B) × (A × B)) ≃ ((A × B) × (A × B)) :=
    { toFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      invFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
      right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl }
  apply Fintype.sum_equiv e
  intro p
  simp only [e, Equiv.coe_fn_mk, smul_eq_mul]
  ring

/-- The (unconjugated) contraction as a genuine curried linear family. -/
noncomputable def contractLinear (C : A → B → EuclideanSpace ℂ (A × B)) :
    (A → ℂ) →ₗ[ℂ] (B → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (A × B) where
  toFun x :=
    { toFun := contract C x
      map_add' := fun y w => by
        simp only [contract, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [contract, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, mul_smul, Finset.smul_sum] }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change contract C (x + z) y = contract C x y + contract C z y
    simp only [contract, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change contract C (c • x) y = c • contract C x y
    simp only [contract, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum]

/-- A finite PPT matrix gives the complex-linear Gram family and the conjugated
family used in the product-zero and dimension arguments. -/
theorem ppt_has_crossed_gram (M : Matrix (A × B) (A × B) ℂ)
    (hM : M.PosSemidef) (hP : (partialFirst M).PosSemidef) :
    ∃ (C Cp : Matrix (A × B) (A × B) ℂ),
      M = Cᴴ * C ∧ partialFirst M = Cpᴴ * Cp ∧
      CrossGram (fun x y => contractLinear (fun a b => euclideanColumn C (a,b)) x y)
        (fun x y => contractLinear (fun a b => euclideanColumn Cp (a,b)) (fun i => star (x i)) y) := by
  obtain ⟨C, Cp, hC, hCp, h⟩ := ppt_has_crossed_columns M hM hP
  exact ⟨C, Cp, hC, hCp, crossGram_contract h⟩

#print axioms ppt_has_crossed_gram
#print axioms ppt_has_crossed_columns
#print axioms crossGram_contract
end PPTRank
