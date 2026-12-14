import Suite.PPTV15GroupedGram
import Suite.PPTV15LabelProjector
import Suite.PPTV15ProjectorSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L D : Type} [Fintype Q] [Fintype L] [Fintype D]
variable [DecidableEq Q] [DecidableEq L] [DecidableEq D]
local notation "W" => D→ℂ
local notation "Z" => ((Q×L)×D)→ℂ

theorem overlapGram_supported (K : L→Submodule ℂ W) (P : L→Matrix D D ℂ)
    (hP : ∀ a, (P a).IsHermitian) (hFix : ∀ a v, v∈K a → P a*ᵥv=v) :
    labelProjector P*overlapGram K*labelProjector P=overlapGram K := by
  unfold overlapGram gramFamily
  apply support_finite_sum
  intro j _
  let v : W := (overlapBasis K j.1.1 j.1.2 j.2).val
  have hv : v∈K j.1.1 ⊓ K j.1.2 := (overlapBasis K j.1.1 j.1.2 j.2).property
  have e : labelProjector P*ᵥoverlapDifference j.1.1 j.1.2 v =
      overlapDifference j.1.1 j.1.2 v := by
    change labelProjector P *ᵥ (placeLabel j.1.1 v-placeLabel j.1.2 v)=_
    rw [Matrix.mulVec_sub,labelProjector_place,labelProjector_place,
      hFix j.1.1 v hv.1,hFix j.1.2 v hv.2]
    rfl
  exact pairOuter_supported _ (labelProjector_hermitian P hP) _ _ e e

/-- Actual direct-sum support of the chosen overlap Gram C0. -/
theorem groupedGram_supported (K : Q→L→Submodule ℂ W) (P : Q×L→Matrix D D ℂ)
    (hP : ∀ a, (P a).IsHermitian) (hFix : ∀ q a v, v∈K q a → P (q,a)*ᵥv=v) :
    labelProjector P*groupedGram K*labelProjector P=groupedGram K := by
  apply Matrix.ext_of_mulVec_single
  intro c
  let z : Z := Pi.single c 1
  change (labelProjector P*groupedGram K*labelProjector P)*ᵥz=groupedGram K*ᵥz
  ext ⟨⟨q,a⟩,i⟩
  let qs : (L×D)→ℂ := fun b => z ((q,b.1),b.2)
  let QP := labelProjector (fun a => P (q,a))
  have h := overlapGram_supported (K q) (fun a => P (q,a)) (fun a => hP (q,a)) (hFix q)
  have he (b : L×D) :
      (labelProjector P*ᵥz) ((q,b.1),b.2)=(QP*ᵥqs) b := by
    rcases b with ⟨b,j⟩
    rw [labelProjector_mulVec,labelProjector_mulVec]
  have hh : (fun d => (groupedGram K*ᵥ(labelProjector P*ᵥz)) ((q,a),d)) =
      (fun d => (overlapGram (K q)*ᵥ(QP*ᵥqs)) (a,d)) := by
    funext d
    rw [groupedGram_mulVec K (labelProjector P*ᵥz) q (a,d),funext he]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,labelProjector_mulVec,hh]
  rw [groupedGram_mulVec K z q (a,i)]
  have e := labelProjector_mulVec (fun a => P (q,a)) (overlapGram (K q)*ᵥ(QP*ᵥqs)) a i
  rw [← e,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  change (((labelProjector fun a => P (q,a))*overlapGram (K q)*(labelProjector fun a => P (q,a)))*ᵥqs) (a,i) = _
  rw [h]

#print axioms groupedGram_supported
end
end LeanSuite.PPTSlot
