import Suite.PPTV23HSBlock
import Suite.PPTV22LeastIndex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "J" => PPTChoi.choi

def sourceExitRate (q : I→I→ℝ) (i : I) : ℝ := ∑ j,q i j

def sourceWeightedJumps (q : I→I→ℝ) (G : I→I→Local) : E :=
  assembledBlockLinearMap (fun _ : I => A) (fun i j => (q i j:ℂ)•G i j)

def sourceLoss (q : I→I→ℝ) : E where
  toFun X := fun p r => (((sourceExitRate q p.1+sourceExitRate q r.1)/2:ℝ):ℂ)*X p r
  map_add' X Y := by ext p r; change _ * (X p r+Y p r)=_; simp only [mul_add]; rfl
  map_smul' c X := by
    ext p r
    change _*(c*X p r)=c*(_*X p r)
    ring

def sourceBlockDephase : E :=
  assembledBlockLinearMap (fun _ : I => A) (fun i j => if i=j then LinearMap.id else 0)

def reversibleJumpGenerator (q : I→I→ℝ) (G : I→I→Local) (dephase : ℝ) : E :=
  sourceWeightedJumps q G-sourceLoss q+(dephase:ℂ)•(sourceBlockDephase-LinearMap.id)

theorem sourceLoss_hs_selfadjoint (q : I→I→ℝ) : HSSelfAdjoint (sourceLoss (A:=A) q) := by
  intro X Y
  simp only [sourceLoss,hsPair,LinearMap.coe_mk,AddHom.coe_mk,star_mul',Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem choiAdjoint_real_smul {B C : Type} (t : ℝ) (X : Matrix (B×C) (B×C) ℂ) :
    hsAdjointChoi ((t:ℂ)•X)=(t:ℂ)•hsAdjointChoi X := by
  ext p q
  simp [hsAdjointChoi,swapParties,Matrix.smul_apply,smul_eq_mul,star_mul',mul_comm,Complex.star_def]

theorem sourceWeightedJump_hs_selfadjoint (q : I→I→ℝ) (G : I→I→Local)
    (qs : ∀ i j,q i j=q j i)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) :
    HSSelfAdjoint (sourceWeightedJumps q G) := by
  apply choi_hsSymmetric_selfAdjoint
  apply assembled_hsSymmetric
  intro i j
  rw [choi_smul_linear,choi_smul_linear,choiAdjoint_real_smul,gs i j,qs i j]

theorem sourceBlockDephase_hs_selfadjoint : HSSelfAdjoint (sourceBlockDephase : E) := by
  apply choi_hsSymmetric_selfAdjoint
  apply assembled_hsSymmetric
  intro i j
  by_cases e : i=j
  · subst j
    simp only [if_true]
    ext p q
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp [hsAdjointChoi,swapParties,PPTChoi.choi,Matrix.stdBasisMatrix,and_comm,eq_comm]
  · simp [e,Ne.symm e,choi_linear_zero,hsAdjointChoi,swapParties]

theorem hsPair_add_left (X Y Z : M) : hsPair (X+Y) Z=hsPair X Z+hsPair Y Z := by
  simp [hsPair,add_mul,Finset.sum_add_distrib]
theorem hsPair_add_right (X Y Z : M) : hsPair X (Y+Z)=hsPair X Y+hsPair X Z := by
  simp [hsPair,mul_add,Finset.sum_add_distrib]
theorem hsPair_sub_left (X Y Z : M) : hsPair (X-Y) Z=hsPair X Z-hsPair Y Z := by
  simp [hsPair,sub_mul,Finset.sum_sub_distrib]
theorem hsPair_sub_right (X Y Z : M) : hsPair X (Y-Z)=hsPair X Y-hsPair X Z := by
  simp [hsPair,mul_sub,Finset.sum_sub_distrib]
theorem hsPair_real_scale_left (s : ℝ) (X Y : M) : hsPair ((s:ℂ)•X) Y=(s:ℂ)*hsPair X Y := by
  simp [hsPair,Matrix.smul_apply,smul_eq_mul,star_mul',mul_assoc,mul_left_comm,← Finset.mul_sum,Complex.star_def]
theorem hsPair_real_scale_right (s : ℝ) (X Y : M) : hsPair X ((s:ℂ)•Y)=(s:ℂ)*hsPair X Y := by
  simp [hsPair,Matrix.smul_apply,smul_eq_mul,mul_left_comm,← Finset.mul_sum]

theorem source_reversible_generator_HS (q : I→I→ℝ) (G : I→I→Local) (dephase : ℝ)
    (qs : ∀ i j,q i j=q j i)
    (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i)) :
    HSSelfAdjoint (reversibleJumpGenerator q G dephase) := by
  intro X Y
  simp only [reversibleJumpGenerator,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,hsPair_add_left,hsPair_add_right,hsPair_sub_left,hsPair_sub_right,
    hsPair_real_scale_left,hsPair_real_scale_right,sourceWeightedJump_hs_selfadjoint q G qs gs X Y,
    sourceLoss_hs_selfadjoint q X Y,sourceBlockDephase_hs_selfadjoint X Y]

#print axioms source_reversible_generator_HS
end
end LeanSuite.PPTSlot
