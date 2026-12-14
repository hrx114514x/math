import Suite.FranklV10MaskedConstants

namespace FranklV10MaskedPrefix
open Finset
noncomputable section
variable {I : Type*}

/-- Only positions where the first history is present expose the matching
second bit. Others are structurally absent from the observation. -/
def observed (x y : I→Bool) : I→Option Bool := fun i => if x i then some (y i) else none

/-- The real masked-prefix observation has exactly the same fibers as
observing the intersection together with the first history. -/
theorem mask_history_fibers (P : Finset I) (x y y' : I→Bool) :
    (∀ i∈P,observed x y i=observed x y' i) ↔
      (∀ i∈P,(x i && y i)=(x i && y' i)) := by
  refine ⟨?_,?_⟩ <;> intro h i hi <;>
    cases hx : x i <;> simpa [observed,hx] using h i hi

theorem observed_iff_actual (P : Finset I) (x y y' : I→Bool) :
    (∀ i∈P,observed x y i=observed x y' i) ↔ (∀ i∈P,x i=true → y i=y' i) := by
  constructor
  · intro h i hi hxi
    simpa [observed,hxi] using h i hi
  · intro h i hi
    cases hxi : x i
    · simp [observed,hxi]
    · simpa [observed,hxi] using h i hi hxi

/-- If the left prefix agrees with the fixed first history, rewritten
observations remain exact even when the current first bit is not disclosed. -/
theorem actual_prefix_event (P : Finset I) (x₀ x y₀ y : I→Bool) :
    ((∀ i∈P,x i=x₀ i) ∧ (∀ i∈P,(x i && y i)=(x₀ i && y₀ i))) ↔
    ((∀ i∈P,x i=x₀ i) ∧ (∀ i∈P,observed x₀ y i=observed x₀ y₀ i)) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,(mask_history_fibers P x₀ y y₀).mpr ?_⟩
    intro i hi
    simpa only [h i hi] using k i hi
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro i hi
    rw [h i hi]
    exact (mask_history_fibers P x₀ y y₀).mp k i hi

end
end FranklV10MaskedPrefix
#print axioms FranklV10MaskedPrefix.actual_prefix_event
