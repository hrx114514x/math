import Suite.FKSSamplingThinManyCharge
import Suite.FKSSamplingExecutableGainPick
import Suite.FKSSamplingGaussianCached

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
variable {E : Type} [LinearOrder E] [Fintype E]

/-- Actual sorted clipping, materializing the min of each original
marginal and its target before the prescribed sequence of thin calls. -/
def samplingSortedClipCharged (y : E→ℚ) (L : List (SamplingAtom E)) :
    SamplingScalarTrace (List (SamplingAtom E)) :=
  let labels := (Finset.univ : Finset E).sort (·≤·)
  let req := samplingGaussianCache labels (fun e=>min (y e) (listSampleMarginal e L))
  let T := samplingThinManyCharged req labels L
  ⟨T.value,labels.length*(L.length+1)+T.ratOps,T.amounts⟩

theorem sampling_sorted_clip_charged_result (y : E→ℚ) (L : List (SamplingAtom E)) :
    (samplingSortedClipCharged y L).value=samplingSortedClip y L := by
  have HC (e : E) : e∈(Finset.univ : Finset E).sort (·≤·) := by simp
  simp only [samplingSortedClipCharged,samplingSortedClip,sampling_thin_many_charged_result,
    sampling_gaussian_cache_eq _ HC]

theorem sampling_sorted_clip_charged_budget (y : E→ℚ) (L : List (SamplingAtom E)) :
    let N := Fintype.card E
    (samplingSortedClipCharged y L).ratOps≤
      N*(L.length+1)+N*(3*(L.length+N)+1) := by
  intro N
  let labels := (Finset.univ : Finset E).sort (·≤·)
  let req := samplingGaussianCache labels (fun e=>min (y e) (listSampleMarginal e L))
  have hLen : labels.length=N := by simp [labels,N]
  have H := sampling_thin_many_charged_budget req labels L
  rw [hLen] at H
  change labels.length*(L.length+1)+(samplingThinManyCharged req labels L).ratOps≤_
  rw [hLen]
  exact Nat.add_le_add_left H _

#print axioms sampling_sorted_clip_charged_result
#print axioms sampling_sorted_clip_charged_budget
end FKS
