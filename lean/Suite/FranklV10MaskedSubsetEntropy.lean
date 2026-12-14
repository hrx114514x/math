import Suite.FranklV10MaskedInfoTheorem
import Suite.FranklV10MaskedSubsetDeficit
import Suite.FranklV10MaskedObserveInjective
import Suite.FranklV10MaskedInfoDigit
import Suite.FranklV10MaskedInfoChain
import Suite.FranklV10MaskedWorldMaskEntropy

namespace FranklV10MaskedSubsetEntropy
open Finset Function FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit FranklV10MaskedInfoChain
open FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy FranklV10MaskedSubsetDeficit
open FranklV10MaskedJointChain FranklV10MaskedObserveInjective
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def selectedMask (X : Words U) (n : ℕ) (u : U) : Finset (Fin n) :=
  Finset.univ.filter (fun k => X.bit u k=true)

def paddedBits {n : ℕ} (S : Finset (Fin n)) (word : {i : Fin n // i∈S}→Bool) (k : ℕ) : Bool :=
  if hn : k<n then if hs : (⟨k,hn⟩ : Fin n)∈S then word ⟨⟨k,hn⟩,hs⟩ else false else false

theorem paddedBits_selected {n : ℕ} (S : Finset (Fin n)) (word : {i : Fin n // i∈S}→Bool) (i : {i : Fin n // i∈S}) :
    paddedBits S word i.1=word i := by
  unfold paddedBits
  rw [dif_pos (i.1.isLt),dif_pos i.2]

theorem padded_trace_injective {n : ℕ} (S : Finset (Fin n)) :
    Injective (trace (paddedBits S) n) := by
  intro a b hab
  funext i
  rw [← paddedBits_selected S a i,← paddedBits_selected S b i,
    ← historyDigit_trace (paddedBits S) a i.1.isLt,← historyDigit_trace (paddedBits S) b i.1.isLt,hab]

/-- No entropy is introduced by padding unselected positions with
zeros: this exactly identifies the proved word-mask entropy with
the actual selected-coordinate entropy in (2), (5), and (8). -/
theorem mask_entropy_is_subset_entropy (X : Words U) (Y : Words V) (n : ℕ) (u : U) :
    maskEntropy X Y n u=obsEntropy Y.support Y.mass (viewSubset (selectedMask X n u) (fun v i => Y.bit v i)) := by
  let S := selectedMask X n u
  let view := viewSubset S (fun v i => Y.bit v i)
  let code := trace (paddedBits S) n
  have heq (v : V) (k : ℕ) (hk : k<n) : maskedBits X Y u v k=paddedBits S (view v) k := by
    unfold paddedBits
    rw [dif_pos hk]
    cases h : X.bit u k
    · have hn : (⟨k,hk⟩ : Fin n)∉S := by simp [S,selectedMask,h]
      simp [maskedBits,h,hn]
    · have hn : (⟨k,hk⟩ : Fin n)∈S := by simp [S,selectedMask,h]
      simp [maskedBits,h,hn,view,viewSubset]
  have htrace : trace (maskedBits X Y u) n = code ∘ view := by
    funext v
    calc
      _ = trace (fun w => paddedBits S (view w)) n v :=
        FranklV10MaskedInfoConditional.trace_congr_prefix v (heq v)
      _ = _ := FranklV10MaskedInfoTheorem.trace_pullback view (paddedBits S) n v
  unfold maskEntropy
  rw [← observation_trace_entropy,htrace]
  exact observation_entropy_injective _ _ view code (padded_trace_injective S)

end
end FranklV10MaskedSubsetEntropy
#print axioms FranklV10MaskedSubsetEntropy.mask_entropy_is_subset_entropy
