import Suite.PPTProductZerosTensorVolume
import Suite.PPTV15ChoiRealization

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {A B I J R S : Type}
  [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

def pencilInputProjector (x : A→ℂ) : Matrix A A ℂ :=
  Matrix.of fun i j => x i * star (x j)

theorem pencil_choi_real_product_zero_slice (X : Matrix (A×B) (A×B) ℂ)
    (x : A→ℂ) (y : B→ℂ) (realx : ∀ i, star (x i)=x i)
    (zero : X *ᵥ prodVec x y=0) :
    (mapFromChoi X (pencilInputProjector x)) *ᵥ y=0 := by
  ext b
  have Z (a : A) : (∑ i, ∑ j, X (a,b) (i,j)*(x i*y j))=0 := by
    simpa [Matrix.mulVec,dotProduct,prodVec,Fintype.sum_prod_type] using congrFun zero (a,b)
  calc
    _ = ∑ a, x a * (∑ i, ∑ j, X (a,b) (i,j)*(x i*y j)) := by
      simp only [mapFromChoi,pencilInputProjector,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVec,dotProduct,
        Matrix.of_apply,realx,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp [Z]

theorem pencil_choi_real_product_zero_slice_singular (X : Matrix (A×B) (A×B) ℂ)
    (x : A→ℂ) (y : B→ℂ) (realx : ∀ i, star (x i)=x i) (ynz : y≠0)
    (zero : X *ᵥ prodVec x y=0) :
    (mapFromChoi X (pencilInputProjector x)).det=0 := by
  by_contra non
  have unit : IsUnit (mapFromChoi X (pencilInputProjector x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr non)
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr unit
  apply ynz
  apply inj
  rw [pencil_choi_real_product_zero_slice X x y realx zero,Matrix.mulVec_zero]

/-- For the actual slice L(P_x) of any finite Choi matrix, a true real
product zero implies that the volume pairing of its two tensor ranges
vanishes. In particular this applies to the paper's antisymmetric
columns once those inclusions are substituted. This uses bilinear
transpose, as does the paper's coefficient of top wedge volume. -/
theorem pencil_actual_product_zero_compressed_volume (e : I⊕J ≃ B)
    (X : Matrix (A×B) (A×B) ℂ)
    (x : A→ℂ) (y : B→ℂ) (realx : ∀ i, star (x i)=x i) (ynz : y≠0)
    (zero : X *ᵥ prodVec x y=0)
    (V : Matrix (I→B) R ℂ) (W : Matrix (J→B) S ℂ) :
    let M := mapFromChoi X (pencilInputProjector x)
    (pencilRawTensor M I * V)ᵀ * pencilTensorVolume e * (pencilRawTensor M J * W)=0 := by
  dsimp only
  rw [Matrix.transpose_mul]
  have Z := pencil_singular_tensor_volume_zero e _ (pencil_choi_real_product_zero_slice_singular X x y realx ynz zero)
  calc
    _ = (Vᵀ * (((pencilRawTensor (mapFromChoi X (pencilInputProjector x)) I)ᵀ *
        pencilTensorVolume e) * pencilRawTensor (mapFromChoi X (pencilInputProjector x)) J)) * W := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Z,Matrix.mul_zero,Matrix.zero_mul]

#print axioms pencil_choi_real_product_zero_slice_singular
#print axioms pencil_actual_product_zero_compressed_volume
end
end LeanSuite.PPTSlot
