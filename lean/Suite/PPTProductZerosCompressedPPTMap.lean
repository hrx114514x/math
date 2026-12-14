import Suite.PPTV15ChoiCompression
import Suite.PPTV23HSAdjoint
import Suite.PPTProductZerosExteriorProjectedZero
import Suite.PPTProductZerosComplexSymmetricInclusion

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def pencilTranspose (A : Type) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun M := Mᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pencilBothFixedChoi (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) : Prop :=
  let X := PPTChoi.choi F
  X.PosSemidef ∧ ptLabel X=X ∧ ptWord X=X

theorem pencil_congruence_choi_psd (U : Matrix B A ℂ) :
    (PPTChoi.choi (preCongruence U)).PosSemidef := by
  let G : Matrix Unit (A×B) ℂ := fun _ i=>U i.2 i.1
  have e : PPTChoi.choi (preCongruence U)=Gᴴ*G := by
    ext ⟨i,b⟩ ⟨j,b'⟩
    change preCongruence U (Matrix.stdBasisMatrix i j 1) b b'=_
    rw [preCongruence_unit]
    simp [G,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self G

theorem pencil_real_preCongruence_actual (U : Matrix B A ℂ) (Ur : ∀ b a,star (U b a)=U b a)
    (X : Matrix A A ℂ) :
    preCongruence U X=U*X*Uᴴ := by
  have E : U.map star=U := by ext i j; exact Ur i j
  have T : Uᵀ=Uᴴ := by ext i j; exact (Ur j i).symm
  change U.map star*X*Uᵀ=_
  rw [E,T]

theorem pencil_real_preCongruence_transpose (U : Matrix B A ℂ) (Ur : ∀ b a,star (U b a)=U b a)
    (X : Matrix A A ℂ) :
    (preCongruence U X)ᵀ=preCongruence U Xᵀ := by
  have E : U.map star=U := by ext i j; exact Ur i j
  change (U.map star*X*Uᵀ)ᵀ=U.map star*Xᵀ*Uᵀ
  rw [E,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem pencil_mapFromChoi_input_transpose (X : Matrix (A×B) (A×B) ℂ)
    (fixed : ptLabel X=X) (M : Matrix A A ℂ) :
    mapFromChoi X Mᵀ=mapFromChoi X M := by
  ext b b'
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (congrFun fixed (i,b)) (j,b')
  change X (j,b) (i,b')=X (i,b) (j,b') at h
  rw [h]

theorem pencil_mapFromChoi_output_transpose (X : Matrix (A×B) (A×B) ℂ)
    (fixed : ptWord X=X) (M : Matrix A A ℂ) :
    (mapFromChoi X M)ᵀ=mapFromChoi X M := by
  ext b b'
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (congrFun fixed (i,b)) (j,b')
  change X (i,b') (j,b)=X (i,b) (j,b') at h
  rw [h]

theorem pencil_choi_label_fixed_of_input (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (h : ∀ M,F Mᵀ=F M) : ptLabel (PPTChoi.choi F)=PPTChoi.choi F := by
  ext ⟨i,b⟩ ⟨j,c⟩
  have eq : (Matrix.stdBasisMatrix i j (1:ℂ))ᵀ=Matrix.stdBasisMatrix j i 1 := by
    ext a d
    simp [Matrix.stdBasisMatrix,and_comm]
  change F (Matrix.stdBasisMatrix j i 1) b c=F (Matrix.stdBasisMatrix i j 1) b c
  rw [←eq,h]

theorem pencil_choi_word_fixed_of_output (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (h : ∀ M,(F M)ᵀ=F M) : ptWord (PPTChoi.choi F)=PPTChoi.choi F := by
  ext ⟨i,b⟩ ⟨j,c⟩
  exact congrFun (congrFun (h (Matrix.stdBasisMatrix i j 1)) b) c

/-- The literal two-sided real compression of a Choi-specified local map. -/
def pencilCompressedMap (X : Matrix (A×B) (A×B) ℂ) (U : Matrix A C ℂ) (V : Matrix B D ℂ) :
    Matrix C C ℂ→ₗ[ℂ]Matrix D D ℂ :=
  (preCongruence Vᴴ).comp ((mapFromChoi X).comp (preCongruence U))

theorem pencil_compressed_map_action (X : Matrix (A×B) (A×B) ℂ)
    (U : Matrix A C ℂ) (V : Matrix B D ℂ) (Ur : ∀ a c,star (U a c)=U a c)
    (Vr : ∀ b d,star (V b d)=V b d) (M : Matrix C C ℂ) :
    pencilCompressedMap X U V M=Vᴴ*mapFromChoi X (U*M*Uᴴ)*V := by
  have v : ∀ d b,star (Vᴴ d b)=Vᴴ d b := by
    intro d b
    change star (star (V b d))=star (V b d)
    exact congrArg star (Vr b d)
  unfold pencilCompressedMap
  simp only [LinearMap.comp_apply,pencil_real_preCongruence_actual U Ur,
    pencil_real_preCongruence_actual Vᴴ v,Matrix.conjTranspose_conjTranspose]

theorem pencil_compressed_map_both_fixed
    (X : Matrix (A×B) (A×B) ℂ) (Xpos : X.PosSemidef)
    (XL : ptLabel X=X) (XR : ptWord X=X)
    (U : Matrix A C ℂ) (V : Matrix B D ℂ) (Ur : ∀ a c,star (U a c)=U a c)
    (Vr : ∀ b d,star (V b d)=V b d) :
    pencilBothFixedChoi (pencilCompressedMap X U V) := by
  have v : ∀ d b,star (Vᴴ d b)=Vᴴ d b := by
    intro d b
    change star (star (V b d))=star (V b d)
    exact congrArg star (Vr b d)
  refine ⟨?_,pencil_choi_label_fixed_of_input _ ?_,pencil_choi_word_fixed_of_output _ ?_⟩
  · unfold pencilCompressedMap
    rw [entryContract_from_Choi,entryContract_from_Choi,choi_mapFromChoi]
    exact entryContract_psd _ _ (entryContract_psd _ _ (pencil_congruence_choi_psd U) Xpos)
      (pencil_congruence_choi_psd Vᴴ)
  · intro M
    simp only [pencilCompressedMap,LinearMap.comp_apply,←pencil_real_preCongruence_transpose U Ur,
      pencil_mapFromChoi_input_transpose X XL]
  · intro M
    simp only [pencilCompressedMap,LinearMap.comp_apply,pencil_real_preCongruence_transpose Vᴴ v,
      pencil_mapFromChoi_output_transpose X XR]

#print axioms pencil_compressed_map_both_fixed
#print axioms pencil_compressed_map_action
end
end LeanSuite.PPTSlot
