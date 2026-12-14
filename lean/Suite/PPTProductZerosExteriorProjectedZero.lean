import Suite.PPTProductZerosExteriorIntertwining
import Suite.PPTProductZerosActualTensorVolume

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {B : Type} [Fintype B] [LinearOrder B]
variable {r s : ℕ}

theorem pencil_compound_transpose (n : ℕ) (A : Matrix B B ℂ) :
    (pencilCompound n A)ᵀ = pencilCompound n Aᵀ := by
  ext S T
  change (A.submatrix (pencilWedgeSorted T) (pencilWedgeSorted S)).det =
    (Aᵀ.submatrix (pencilWedgeSorted S) (pencilWedgeSorted T)).det
  rw [←Matrix.det_transpose (A.submatrix (pencilWedgeSorted T) (pencilWedgeSorted S))]
  rfl

theorem pencil_singular_projected_hodge_zero (e : Fin r⊕Fin s ≃ B)
    (A : Matrix B B ℂ) (singular : A.det=0) :
    (pencilCompound r A)ᵀ*pencilComplementHodge e*pencilCompound s A=0 := by
  let U := pencilAntisymInclusion B r
  let V := pencilAntisymInclusion B s
  let Ar := pencilRawTensor A (Fin r)
  let As := pencilRawTensor A (Fin s)
  let W := pencilTensorVolume e
  have Z : (Ar*U)ᵀ*W*(As*V)=0 := by
    rw [Matrix.transpose_mul]
    calc
      _ = Uᵀ*((Arᵀ*W)*As)*V := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [show (Arᵀ*W)*As=0 from pencil_singular_tensor_volume_zero e A singular,
          Matrix.mul_zero,Matrix.zero_mul]
  have L : Ar*U=U*pencilCompound r A := pencil_antisym_tensor_intertwines r A
  have R : As*V=V*pencilCompound s A := pencil_antisym_tensor_intertwines s A
  rw [L,R,Matrix.transpose_mul] at Z
  have Q : (pencilCompound r A)ᵀ*(Uᵀ*W*V)*pencilCompound s A=0 := by
    calc
      _ = ((pencilCompound r A)ᵀ*Uᵀ)*W*(V*pencilCompound s A) := by simp only [Matrix.mul_assoc]
      _ = 0 := Z
  rw [show Uᵀ*W*V=((Real.sqrt (r.factorial:ℝ):ℂ)*(Real.sqrt (s.factorial:ℝ):ℂ)) •
        pencilComplementHodge e from pencil_normalized_antisym_volume_sandwich e,
    Matrix.mul_smul,Matrix.smul_mul] at Q
  have nz (n : ℕ) : (Real.sqrt (n.factorial:ℝ):ℂ)≠0 := by
    have h : (0:ℝ)<Real.sqrt (n.factorial:ℝ) := by positivity
    exact_mod_cast (ne_of_gt h)
  exact (smul_eq_zero.mp Q).resolve_left (mul_ne_zero (nz r) (nz s))

variable {A : Type} [Fintype A] [DecidableEq A]

theorem pencil_slice_transpose_of_bob_fixed (X : Matrix (A×B) (A×B) ℂ)
    (fixed : ptWord X=X) (x : A→ℂ) :
    (mapFromChoi X (pencilInputProjector x))ᵀ=mapFromChoi X (pencilInputProjector x) := by
  ext u v
  simp only [Matrix.transpose_apply,mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (congrFun fixed (i,u)) (j,v)
  change X (i,v) (j,u)=X (i,u) (j,v) at h
  rw [h]

/-- The actual products of the two compressed exterior slices in the
original two-link construction vanish on real pencil zero nodes. -/
theorem pencil_actual_complementary_compound_product_zero (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (A×B) (A×B) ℂ) (fixed : ptWord X=X)
    (x : A→ℂ) (y : B→ℂ) (realx : ∀ i,star (x i)=x i)
    (ynz : y≠0) (zero : X*ᵥprodVec x y=0) :
    let M := mapFromChoi X (pencilInputProjector x)
    pencilCompound r M *
      (pencilComplementHodge e*(pencilCompound s M)ᵀ*(pencilComplementHodge e)ᴴ)=0 := by
  let M := mapFromChoi X (pencilInputProjector x)
  have ms : M.det=0 := pencil_choi_real_product_zero_slice_singular X x y realx ynz zero
  have mt : Mᵀ=M := pencil_slice_transpose_of_bob_fixed X fixed x
  have H := pencil_singular_projected_hodge_zero e M ms
  rw [pencil_compound_transpose,mt] at H
  change _ = (0 : Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ)
  rw [pencil_compound_transpose,mt]
  calc
    _ = (pencilCompound r M*pencilComplementHodge e*pencilCompound s M)*
        (pencilComplementHodge e)ᴴ := by simp only [Matrix.mul_assoc,M]
    _ = 0 := by rw [H,Matrix.zero_mul]

/-- Original trace witness on a true zero node, with the S_r and S_s
slices evaluated as the actual normalized exterior compressions. -/
theorem pencil_actual_projected_trace_zero (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (A×B) (A×B) ℂ) (fixed : ptWord X=X)
    (x : A→ℂ) (y : B→ℂ) (realx : ∀ i,star (x i)=x i)
    (ynz : y≠0) (zero : X*ᵥprodVec x y=0) :
    let M := mapFromChoi X (pencilInputProjector x)
    let Sr := (pencilAntisymInclusion B r)ᴴ*pencilRawTensor M (Fin r)*pencilAntisymInclusion B r
    let Ss := (pencilAntisymInclusion B s)ᴴ*pencilRawTensor M (Fin s)*pencilAntisymInclusion B s
    (Sr*(pencilComplementHodge e*Ssᵀ*(pencilComplementHodge e)ᴴ)).trace=0 := by
  dsimp only
  rw [pencil_antisym_projected_action,pencil_antisym_projected_action,
    pencil_actual_complementary_compound_product_zero e X fixed x y realx ynz zero,Matrix.trace_zero]

#print axioms pencil_actual_projected_trace_zero
#print axioms pencil_singular_projected_hodge_zero
#print axioms pencil_actual_complementary_compound_product_zero
end
end LeanSuite.PPTSlot
