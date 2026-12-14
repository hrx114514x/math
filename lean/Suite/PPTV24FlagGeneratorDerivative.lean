import Suite.PPTV24ResetGeneratorDerivative

namespace LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
local notation "L" Z => (Matrix Z Z ℂ→ₗ[ℂ]Matrix Z Z ℂ)
local notation "C" Z => Matrix (Z×Z) (Z×Z) ℂ
local notation "S" => A⊕B
local notation "J" => PPTChoi.choi

private def flagLeftCLM : (C A)→L[ℝ](C S) :=
  LinearMap.toContinuousLinearMap ({
    toFun := flagEmbedLeft
    map_add' := by
      intro X Y
      ext ⟨i,j⟩ ⟨k,l⟩
      cases i <;> cases j <;> cases k <;> cases l <;>
        simp [flagEmbedLeft,Matrix.add_apply]
    map_smul' := by
      intro a X
      ext ⟨i,j⟩ ⟨k,l⟩
      cases i <;> cases j <;> cases k <;> cases l <;>
        simp [flagEmbedLeft,Matrix.smul_apply] } : (C A)→ₗ[ℝ](C S))

private def flagRightCLM : (C B)→L[ℝ](C S) :=
  LinearMap.toContinuousLinearMap ({
    toFun := flagEmbedRight
    map_add' := by
      intro X Y
      ext ⟨i,j⟩ ⟨k,l⟩
      cases i <;> cases j <;> cases k <;> cases l <;>
        simp [flagEmbedRight,Matrix.add_apply]
    map_smul' := by
      intro a X
      ext ⟨i,j⟩ ⟨k,l⟩
      cases i <;> cases j <;> cases k <;> cases l <;>
        simp [flagEmbedRight,Matrix.smul_apply] } : (C B)→ₗ[ℝ](C S))

theorem flagBathMap_has_choiGenerator (U : ℝ→L A) (V : ℝ→L B) (w : ℝ→ℂ)
    (G : L A) (H : L B) (d : ℂ) (hU : HasChoiGenerator U G) (hV : HasChoiGenerator V H)
    (hW : HasDerivAt w d 0) :
    HasChoiGenerator (fun t=>flagBathMap (U t) (V t) (w t)) (flagBathMap G H d) := by
  let u : (C A)→L[ℝ](C S) := flagLeftCLM
  let v : (C B)→L[ℝ](C S) := flagRightCLM
  have z1 := u.hasFDerivAt.comp_hasDerivAt 0 hU
  have z2 := v.hasFDerivAt.comp_hasDerivAt 0 hV
  have z3 := hW.smul (hasDerivAt_const (0:ℝ) (flagCrossChoi A B))
  have Z := (z1.add z2).add z3
  change HasDerivAt (fun t=>flagEmbedLeft (J (U t))+flagEmbedRight (J (V t))+w t•flagCrossChoi A B)
    (flagEmbedLeft (J G)+flagEmbedRight (J H)+(w 0•(0:C S)+d•flagCrossChoi A B)) 0 at Z
  simpa only [HasChoiGenerator,flagBathMap_choi,smul_zero,zero_add] using Z

def thresholdBathGenerator : L B :=
  ((-flagBathRate B:ℝ):ℂ)•(LinearMap.id:L B)+((flagBathRate B:ℝ):ℂ)•depolarizeMap

theorem thresholdBath_has_choiGenerator :
    HasChoiGenerator (thresholdBathChannel (A:=B)) (thresholdBathGenerator (B:=B)) := by
  have z : J (0:L B)=0 := by ext i j; simp [PPTChoi.choi]
  have h : HasChoiGenerator (fun _ => (LinearMap.id:L B)) (0:L B) := by
    rw [HasChoiGenerator,z]
    exact hasDerivAt_const _ _
  have H := reset_has_choiGenerator _ _ (flagBathRate B) rfl h
  simpa only [thresholdBath_as_general_reset,thresholdBathGenerator,zero_add] using H

def thresholdFlagGenerator (G : L A) (c δ : ℝ) : L S :=
  flagBathMap G (thresholdBathGenerator (B:=B))
    ((-((c+flagBathRate B)/2+δ):ℝ):ℂ)

theorem thresholdFlag_has_choiGenerator (G : L A) (c δ : ℝ) :
    HasChoiGenerator (thresholdFlagSemigroup (B:=B) G c δ)
      (thresholdFlagGenerator (B:=B) G c δ) :=
  flagBathMap_has_choiGenerator _ _ _ _ _ _ (expGenerator_has_choiGenerator G)
    thresholdBath_has_choiGenerator (realClockWeight_deriv_complex _)

/-- The explicit original scaled fast clock has a genuine
self-adjoint infinitesimal Hilbert--Schmidt generator. -/
theorem explicitFastFlag_has_selfAdjoint_choiGenerator (G : L A) (c δ γ τ : ℝ)
    (HG : HSSelfAdjoint G) :
    ∃ V : L S, HasChoiGenerator
       (fun t=>semigroupReset (thresholdFlagSemigroup (B:=B) G c δ) γ (τ*t)) V ∧
       HSSelfAdjoint V := by
  have H := choiGenerator_rescale _ _ τ (reset_has_choiGenerator _ _ γ
    (thresholdFlagSemigroup_zero G c δ) (thresholdFlag_has_choiGenerator (B:=B) G c δ))
  exact ⟨_,H,choiGenerator_selfAdjoint _ _ H
    (fun t=>mixDepolarize_selfadjoint _ (thresholdFlagSemigroup_selfadjoint G c δ _ HG) _)⟩

#print axioms thresholdFlag_has_choiGenerator
#print axioms explicitFastFlag_has_selfAdjoint_choiGenerator
end
end LeanSuite.PPTSlot
