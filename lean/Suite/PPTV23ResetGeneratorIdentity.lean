import Suite.PPTV23MixSemigroupReset
import Suite.PPTV23ReversibleUniformization

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Matrix.L2OpNorm
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : L)

def generatorWithReset (G : L) (γ : ℝ) : L := G+(γ:ℂ)•(D-LinearMap.id)

theorem depol_annihilates_derivative (G : L) (u : G 1=0) (tr : ∀ X,(G X).trace=0) :
    LinearMap.comp D G=0 ∧ G.comp D=0 := by
  constructor
  · apply LinearMap.ext
    intro X
    simp [depolarizeMap_apply,tr]
  · apply LinearMap.ext
    intro X
    simp [depolarizeMap_apply,u]

theorem expGenerator_depolarizing (s : ℝ) :
    expGenerator (D-LinearMap.id) s = mixDepolarize LinearMap.id (Real.exp (-s)) := by
  rw [exponential_uniformization _ 1 s one_ne_zero]
  have j : uniformizedMap (D-LinearMap.id) 1=D := by
    simp [uniformizedMap]
  rw [j,one_mul]
  unfold poissonMap
  have idem : superMatrix D*superMatrix D=superMatrix D := by
    rw [←map_mul]
    exact congrArg superMatrix depolarize_idempotent
  rw [poissonFunctional_idempotent (superMatrix D) idem]
  apply superMatrix.injective
  simp only [AlgEquiv.apply_symm_apply]
  rw [mixDepolarize,map_add,map_smul,map_smul,show (LinearMap.id:L)=1 from rfl,map_one]
  rfl

theorem expGenerator_with_reset (G : L) (γ s : ℝ)
    (u : G 1=0) (tr : ∀ X,(G X).trace=0) :
    expGenerator (generatorWithReset G γ) s=semigroupReset (expGenerator G) γ s := by
  obtain ⟨left,right⟩ := depol_annihilates_derivative G u tr
  let V : L := D-LinearMap.id
  have c : Commute (superMatrix G) (superMatrix V) := by
    unfold Commute SemiconjBy
    rw [←map_mul,←map_mul]
    congr 1
    change G.comp (D-LinearMap.id)=(D-LinearMap.id).comp G
    rw [LinearMap.comp_sub,LinearMap.sub_comp,right,left,LinearMap.comp_id,LinearMap.id_comp]
  have sc : Commute (s•superMatrix G) ((γ*s)•superMatrix V) :=
    ((c.smul_left s).smul_right (γ*s))
  have e : s•superMatrix (generatorWithReset G γ)=s•superMatrix G+(γ*s)•superMatrix V := by
    rw [generatorWithReset,map_add,map_smul,smul_add]
    change _+((s:ℂ)•((γ:ℂ)•superMatrix V))=_+(((γ*s:ℝ):ℂ)•superMatrix V)
    rw [smul_smul,Complex.ofReal_mul,mul_comm (s:ℂ)]
  have formula : expGenerator (generatorWithReset G γ) s=
      (expGenerator G s).comp (expGenerator V (γ*s)) := by
    unfold expGenerator
    rw [e,NormedSpace.exp_add_of_commute sc,map_mul]
    rfl
  rw [formula,show V=D-LinearMap.id from rfl,expGenerator_depolarizing]
  unfold semigroupReset mixDepolarize
  rw [LinearMap.comp_add,LinearMap.comp_smul,LinearMap.comp_smul,LinearMap.comp_id,
    depolarize_absorbed _ (expGenerator_unital G u s)]

theorem generatorWithReset_selfadjoint (G : L) (γ : ℝ) (g : HSSelfAdjoint G) :
    HSSelfAdjoint (generatorWithReset G γ) := by
  apply superMatrix_hermitian_selfAdjoint
  have d := superMatrix_selfAdjoint_hermitian D (choi_hsSymmetric_selfAdjoint D hs_depolarizing_choi)
  have p := superMatrix_selfAdjoint_hermitian G g
  rw [generatorWithReset,map_add,map_smul,map_sub,show (LinearMap.id:L)=1 from rfl,map_one]
  apply Matrix.IsHermitian.add p
  have h := d.sub Matrix.isHermitian_one
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,(show ((superMatrix D)-(1:C))ᴴ=superMatrix D-1 from h)]
  simp

#print axioms expGenerator_with_reset
#print axioms generatorWithReset_selfadjoint
end
end LeanSuite.PPTSlot
