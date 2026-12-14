import Suite.FKSSamplingActualMarkTransfer
import Suite.FKSSamplingActualStarOpen

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1850000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.decEq
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_available_left_contains_actual_pivot (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (s u : Finset E) (f : E) (hf : f∈priceHigh h τ s)
    (Q : Finset (highComponentType ed h τ s u))
    (H : samplingPivotComponent ed h τ s u f hf∈Q) :
    f∈samplingAvailableMarkSideLeft ed (priceHigh h τ s) (priceHigh h τ u) Q :=
  Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,H⟩,rfl⟩

def actualEligibleThirdMark (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (qualify : ∀ s u : Finset E,Finset (highComponentType ed h τ s u))
    (s t u : Finset E) (C : highComponentType ed h τ s t) : Prop :=
  ∃ j : highComponentVertex h τ s t,linkComponentMk ed (priceHigh h τ s) (priceHigh h τ t) j=C ∧
    j.elim
      (fun e=>e.val∈samplingAvailableMarkSideLeft ed (priceHigh h τ s) (priceHigh h τ u) (qualify s u))
      (fun e=>e.val∈samplingAvailableMarkSideLeft ed (priceHigh h τ t) (priceHigh h τ u) (qualify t u))

theorem actual_eligible_third_mark_left (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (qualify : ∀ s u : Finset E,Finset (highComponentType ed h τ s u))
    (s t u : Finset E) (C : highComponentType ed h τ s t)
    (f : E) (hf : f∈priceHigh h τ s)
    (hMem : f∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C)
    (hNew : samplingPivotComponent ed h τ s u f hf∈qualify s u) :
    actualEligibleThirdMark ed h τ qualify s t u C :=
  ⟨Sum.inl ⟨f,hf⟩,((mem_leftMatchingComponent _ _ _ _ _).mp hMem).choose_spec,
    sampling_available_left_contains_actual_pivot ed h τ s u f hf (qualify s u) hNew⟩

theorem actual_eligible_third_mark_right (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (qualify : ∀ s u : Finset E,Finset (highComponentType ed h τ s u))
    (s t u : Finset E) (C : highComponentType ed h τ s t)
    (f : E) (hf : f∈priceHigh h τ t)
    (hMem : f∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C)
    (hNew : samplingPivotComponent ed h τ t u f hf∈qualify t u) :
    actualEligibleThirdMark ed h τ qualify s t u C :=
  ⟨Sum.inr ⟨f,hf⟩,((mem_rightMatchingComponent _ _ _ _ _).mp hMem).choose_spec,
    sampling_available_left_contains_actual_pivot ed h τ t u f hf (qualify t u) hNew⟩

theorem actual_sampling_existential_mark_transfer (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (p : Finset E → ℝ) (hp : ∀ m,0 ≤ p m) (hP : (∑ m,p m)=1)
    (base qualify : ∀ s t : Finset E,Finset (highComponentType ed h τ s t))
    (c : ℝ) (hGood : ∀ s t C,C∈base s t → c ≤ sampleBadMass p (fun u=>actualEligibleThirdMark ed h τ qualify s t u C)) :
    c*independentMean p (fun s t=>((base s t).card:ℝ)) ≤ 
      2*independentMean p (fun s t=>∑ C∈qualify s t,((actualComponentVertices ed
        (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)) := by
  classical
  let good (s t u : Finset E) (C : highComponentType ed h τ s t) :=
    decide (actualEligibleThirdMark ed h τ qualify s t u C)
  let mark (s t u : Finset E) (C : highComponentType ed h τ s t) : highComponentVertex h τ s t :=
    if H : actualEligibleThirdMark ed h τ qualify s t u C then H.choose else C.exists_rep.choose
  refine actual_sampling_mark_transfer ed h τ p hp hP base qualify good mark c ?_ ?_ ?_
  · intro s t C HC
    simpa only [good,decide_eq_true_eq,sampleBadMass] using hGood s t C HC
  · intro s t u C _ H
    have H' := of_decide_eq_true H
    simpa only [mark,dif_pos H'] using H'.choose_spec.1
  · intro s t u C _ H
    have H' := of_decide_eq_true H
    simpa only [mark,dif_pos H'] using H'.choose_spec.2

#print axioms actual_sampling_existential_mark_transfer
end
end FKS
