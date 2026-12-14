import Suite.FranklV10MaskedProduct
import Suite.FranklV10MaskedPrefix

namespace FranklV10MaskedActual
open Finset FranklV10MaskedProduct FranklV10MaskedPrefix
noncomputable section

theorem eventMass_congr {U : Type*} (S : Finset U) (p : U→ℝ)
    (P Q : U→Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ i∈S,P i ↔ Q i) :
    eventMass S p P=eventMass S p Q := by
  unfold eventMass
  exact sum_congr rfl (fun i hi => if_congr (h i hi) rfl rfl)

/-- Actual posterior of a coordinatewise intersection at a concrete prefix.
The restricted second prefix exactly discloses the bits selected by the
first prefix. The assertion includes null events by the 0/0 convention. -/
theorem intersection_forecast {I : Type*}
    (S T : Finset (I→Bool)) (p q : (I→Bool)→ℝ) (P : Finset I) (k : I)
    (x₀ y₀ : I→Bool) [∀ x : I→Bool, Decidable (∀ i∈P,x i=x₀ i)]
    [∀ y : I→Bool, Decidable (∀ i∈P,observed x₀ y i=observed x₀ y₀ i)]
    [∀ xy : (I→Bool)×(I→Bool), Decidable (∀ i∈P,(xy.1 i && xy.2 i)=(x₀ i && y₀ i))] :
    eventMass (S×ˢT) (fun ij => p ij.1*q ij.2)
      (fun ij => ((∀ i∈P,ij.1 i=x₀ i) ∧ (∀ i∈P,(ij.1 i && ij.2 i)=(x₀ i && y₀ i))) ∧
        ij.1 k=true ∧ ij.2 k=true) /
    eventMass (S×ˢT) (fun ij => p ij.1*q ij.2)
      (fun ij => (∀ i∈P,ij.1 i=x₀ i) ∧ (∀ i∈P,(ij.1 i && ij.2 i)=(x₀ i && y₀ i))) =
      (eventMass S p (fun x => (∀ i∈P,x i=x₀ i) ∧ x k=true)/eventMass S p (fun x => ∀ i∈P,x i=x₀ i)) *
      (eventMass T q (fun y => (∀ i∈P,observed x₀ y i=observed x₀ y₀ i) ∧ y k=true) /
        eventMass T q (fun y => ∀ i∈P,observed x₀ y i=observed x₀ y₀ i)) := by
  let X := fun x : I→Bool => ∀ i∈P,x i=x₀ i
  let Y := fun y : I→Bool => ∀ i∈P,observed x₀ y i=observed x₀ y₀ i
  have h₁ := eventMass_congr (S×ˢT) (fun ij => p ij.1*q ij.2)
    (fun ij => ((∀ i∈P,ij.1 i=x₀ i) ∧ (∀ i∈P,(ij.1 i && ij.2 i)=(x₀ i && y₀ i))) ∧
      ij.1 k=true ∧ ij.2 k=true)
    (fun ij => (X ij.1 ∧ ij.1 k=true) ∧ (Y ij.2 ∧ ij.2 k=true)) (by
      intro ij _
      change ((∀ i∈P,ij.1 i=x₀ i) ∧ (∀ i∈P,(ij.1 i && ij.2 i)=(x₀ i && y₀ i))) ∧
        ij.1 k=true ∧ ij.2 k=true ↔ _
      rw [actual_prefix_event P x₀ ij.1 y₀ ij.2]
      change (X ij.1 ∧ Y ij.2) ∧ ij.1 k=true ∧ ij.2 k=true ↔ _
      tauto)
  have h₂ := eventMass_congr (S×ˢT) (fun ij => p ij.1*q ij.2)
    (fun ij => (∀ i∈P,ij.1 i=x₀ i) ∧ (∀ i∈P,(ij.1 i && ij.2 i)=(x₀ i && y₀ i)))
    (fun ij => X ij.1 ∧ Y ij.2) (fun ij _ => actual_prefix_event P x₀ ij.1 y₀ ij.2)
  rw [h₁,h₂,product_cells S T p q (fun i => X i ∧ i k=true) (fun j => Y j ∧ j k=true),
    product_cells S T p q X Y,mul_div_mul_comm]

end
end FranklV10MaskedActual
#print axioms FranklV10MaskedActual.intersection_forecast
