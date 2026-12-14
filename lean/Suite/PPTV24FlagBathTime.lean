import Suite.PPTV24FlagBathLinear
import Suite.PPTV24ThresholdBathActual
import Suite.PPTV23MixSemigroupReset
import Suite.PPTV23ReversibleExponentHS
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
local notation "M" A => Matrix A A ℂ
local notation "L" A => (Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)
local notation "S" => A⊕B

def flagBathRate (B : Type) [Fintype B] := Real.log ((Fintype.card B:ℝ)+1)+1

theorem thresholdBath_as_general_reset (t : ℝ) :
    thresholdBathChannel (A:=B) t =
      semigroupReset (fun _ => (LinearMap.id:L B)) (flagBathRate B) t := rfl

def thresholdFlagSemigroup (G : L A) (c δ t : ℝ) : L S :=
  flagBathMap (expGenerator G t) (thresholdBathChannel (A:=B) t)
    (Real.exp (-(((c+flagBathRate B)/2+δ)*t)):ℝ)

theorem thresholdFlagSemigroup_zero (G : L A) (c δ : ℝ) :
    thresholdFlagSemigroup (B:=B) G c δ 0=LinearMap.id := by
  unfold thresholdFlagSemigroup
  rw [expGenerator_zero,thresholdBath_as_general_reset]
  simp only [semigroupReset,mixDepolarize,mul_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,
    sub_self,Complex.ofReal_zero,zero_smul,add_zero,one_smul]
  exact flagBathMap_id

theorem thresholdFlagSemigroup_comp (G : L A) (c δ s t : ℝ) :
    thresholdFlagSemigroup (B:=B) G c δ (s+t)=
    (thresholdFlagSemigroup (B:=B) G c δ s).comp (thresholdFlagSemigroup (B:=B) G c δ t) := by
  have b (s t : ℝ) : thresholdBathChannel (A:=B) (s+t)=
      (thresholdBathChannel (A:=B) s).comp (thresholdBathChannel (A:=B) t) := by
    simp_rw [thresholdBath_as_general_reset]
    exact semigroupReset_semigroup _ _ (by simp) (by simp) (by simp) s t
  unfold thresholdFlagSemigroup
  rw [expGenerator_comp,b,show -(((c+flagBathRate B)/2+δ)*(s+t))=
    -(((c+flagBathRate B)/2+δ)*s)+ -(((c+flagBathRate B)/2+δ)*t) by ring,Real.exp_add,Complex.ofReal_mul]
  exact flagBathMap_comp _ _ _ _ _ _

theorem thresholdFlagSemigroup_balance (G : L A) (c δ t : ℝ)
    (u : G 1=0) (tr : ∀ X,(G X).trace=0) :
    thresholdFlagSemigroup (B:=B) G c δ t 1=1 ∧
      ∀ X,(thresholdFlagSemigroup (B:=B) G c δ t X).trace=X.trace := by
  have h := mixDepolarize_balanced (LinearMap.id : L B) rfl (fun _ => rfl) (thresholdBathDamping (Fintype.card B) t)
  have eq : thresholdBathChannel (A:=B) t=mixDepolarize (LinearMap.id : L B)
      (thresholdBathDamping (Fintype.card B) t) := rfl
  unfold thresholdFlagSemigroup
  rw [eq]
  exact ⟨flagBathMap_unital _ _ _ (expGenerator_unital G u t) h.1,
    flagBathMap_trace _ _ _ (expGenerator_trace_preserving G tr t) h.2⟩

theorem thresholdFlagSemigroup_selfadjoint (G : L A) (c δ t : ℝ) (g : HSSelfAdjoint G) :
    HSSelfAdjoint (thresholdFlagSemigroup (B:=B) G c δ t) := by
  apply flagBathMap_HS _ _ _
  · exact expGenerator_hsSelfAdjoint _ g _
  · exact mixDepolarize_selfadjoint (LinearMap.id : L B) (fun _ _ => rfl) _

#print axioms thresholdFlagSemigroup_comp
#print axioms thresholdFlagSemigroup_selfadjoint
end
end LeanSuite.PPTSlot
