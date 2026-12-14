import Suite.FKSSamplingPlaneRestoreCharge
import Suite.FKSSamplingOracleClipCharge
import Suite.FKSSamplingPlaneListLift
namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
def samplingRestoreContractedCharged (ed : E→Finset V) (S : Finset E) (y : E→ℚ)
    (L : List (SamplingAtom {e : E // e∉S})) : List (SamplingAtom E) × ℕ :=
  let f : {e : E // e∉S} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let T := samplingSortedClipCharged (fun e : {e : E // e∉S}=>y e.val) L
  let R := samplingPlaneRationalRestoreCharged ed S (samplingLiftList f T.value) y
  (R.value,T.ratOps+R.ratOps)
theorem sampling_restore_contracted_charged_result (ed : E→Finset V) (S : Finset E) (y : E→ℚ)
    (L : List (SamplingAtom {e : E // e∉S})) :
    (samplingRestoreContractedCharged ed S y L).1 = samplingRestoreContractedList ed S y L := by
  simp only [samplingRestoreContractedCharged,samplingRestoreContractedList,
    sampling_sorted_clip_charged_result,sampling_plane_restore_charged_result]
theorem sampling_restore_contracted_charged_budget (ed : E→Finset V) (S : Finset E) (y : E→ℚ)
    (L : List (SamplingAtom {e : E // e∉S})) (M U : ℕ)
    (hM : Fintype.card E≤M) (hL : L.length≤U) (hy : ∀ e,0≤y e)
    (hValid : SamplingListProbability (fun e : {e : E // e∉S}=>contractPlaneEdge ed S e.val) L) :
    (samplingRestoreContractedCharged ed S y L).2≤
      M*(U+1)+M*(3*(U+M)+1)+M*(2*(U+M)+1) := by
  classical
  let X := {e : E // e∉S}
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let T := samplingSortedClipCharged (fun e : X=>y e.val) L
  have hX : Fintype.card X≤M := (Fintype.card_le_of_injective f f.injective).trans hM
  have hS : S.card≤M := (Finset.card_le_univ S).trans hM
  have hClip := sampling_sorted_clip_charged_budget (fun e : X=>y e.val) L
  have hClipB : T.ratOps≤M*(U+1)+M*(3*(U+M)+1) := by
    apply hClip.trans
    dsimp only
    gcongr
  have hT : T.value.length≤U+M := by
    have H := (sampling_sorted_clip_properties
      (fun e : X=>contractPlaneEdge ed S e.val) L (fun e : X=>y e.val)
      hValid.1 hValid.2 (fun e=>hy e.val)).2.2.2
    change T.value.length≤_
    rw [show T.value = samplingSortedClip (fun e : X=>y e.val) L from
      sampling_sorted_clip_charged_result _ _]
    exact H.trans (Nat.add_le_add hL hX)
  have hFill := sampling_plane_restore_charged_budget ed S (samplingLiftList f T.value) y
  have hFillB : (samplingPlaneRationalRestoreCharged ed S (samplingLiftList f T.value) y).ratOps≤
      M*(2*(U+M)+1) := by
    apply hFill.trans
    rw [show (samplingLiftList f T.value).length = T.value.length from List.length_map _]
    gcongr
  exact Nat.add_le_add hClipB hFillB
#print axioms sampling_restore_contracted_charged_budget
end FKS
