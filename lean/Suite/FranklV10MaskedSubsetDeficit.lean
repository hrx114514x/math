import Suite.FranklV10MaskedDeficitIncrement
import Suite.FranklV10MaskedDeficitAverage

namespace FranklV10MaskedSubsetDeficit
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedJointChain FranklV10MaskedObsChain FranklV10MaskedDeficitIncrement
open FranklV10MaskedDeficitAverage FranklV10MaskedInfoLocal
noncomputable section
variable {I W : Type*} [DecidableEq I]

def viewSubset (S : Finset I) (f : W→I→Bool) (w : W) : {i : I // i∈S}→Bool := fun i => f w i.1

def addViewEquiv (S : Finset I) (i : I) (hi : i∉S) :
    ({j : I // j∈insert i S}→Bool) ≃ (({i : I // i∈S}→Bool)×Bool) where
  toFun z := (fun j => z ⟨j.1,mem_insert_of_mem j.2⟩,z ⟨i,mem_insert_self i S⟩)
  invFun zb := fun j => if hj : j.1=i then zb.2 else zb.1 ⟨j.1,(mem_insert.mp j.2).resolve_left hj⟩
  left_inv z := by
    funext j
    dsimp only
    by_cases h : j.1=i
    · rw [dif_pos h]
      congr 1
      exact Subtype.ext h.symm
    · rw [dif_neg h]
  right_inv zb := by
    apply Prod.ext
    · funext j
      dsimp only
      have h : j.1≠i := fun h => hi (h ▸ j.2)
      rw [dif_neg h]
    · simp

theorem subset_view_insert_entropy (Ω : Finset W) (p : W→ℝ) (S : Finset I)
    (f : W→I→Bool) (i : I) (hi : i∉S) :
    obsEntropy Ω p (viewSubset (insert i S) f) =
      obsEntropy Ω p (fun w => (viewSubset S f w,f w i)) := by
  symm
  exact observation_entropy_equiv Ω p (viewSubset (insert i S) f) (addViewEquiv S i hi)

def subsetTotalCorrelation (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool) (S : Finset I) :=
  (∑ i∈S,bitEntropy (∑ w∈Ω.filter (fun w => f w i=true),p w))-
      obsEntropy Ω p (viewSubset S f)

theorem subset_total_correlation_increment (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool)
    (hp : ∀ w∈Ω,0≤p w) (hP : ∑ w∈Ω,p w=1) (S : Finset I) (i : I) (hi : i∉S) :
    0≤subsetTotalCorrelation Ω p f (insert i S)-subsetTotalCorrelation Ω p f S ∧
    subsetTotalCorrelation Ω p f (insert i S)-subsetTotalCorrelation Ω p f S≤
      bitEntropy (∑ w∈Ω.filter (fun w => f w i=true),p w) := by
  have hh := entropy_deficit_append Ω p (viewSubset S f) (fun w => f w i) hp hP
  dsimp only at hh
  unfold subsetTotalCorrelation
  rw [sum_insert hi,subset_view_insert_entropy Ω p S f i hi]
  constructor <;> linarith only [hh.1,hh.2]

theorem subset_total_correlation_monotone (Ω : Finset W) (p : W→ℝ) (f : W→I→Bool)
    (hp : ∀ w∈Ω,0≤p w) (hP : ∑ w∈Ω,p w=1) :
    Monotone (subsetTotalCorrelation Ω p f) := by
  intro S T hST
  have h (R : Finset I) : subsetTotalCorrelation Ω p f S≤subsetTotalCorrelation Ω p f (R∪S) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert i R hi ih =>
      rw [insert_union]
      by_cases h : i∈R∪S
      · simpa only [insert_eq_of_mem h] using ih
      · exact ih.trans (sub_nonneg.mp (subset_total_correlation_increment Ω p f hp hP _ i h).1)
  simpa only [union_eq_left.mpr hST] using h T

end
end FranklV10MaskedSubsetDeficit
#print axioms FranklV10MaskedSubsetDeficit.subset_total_correlation_increment
#print axioms FranklV10MaskedSubsetDeficit.subset_total_correlation_monotone
