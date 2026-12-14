import Suite.FranklV10ShiftMarkerSupport
import Suite.FranklV10ShiftMarkedFrequency
import Suite.FranklV10ShiftSmoothRates

namespace FranklV10ShiftMarkedLaw
open Finset FranklV10ShiftMarkerSupport FranklV10ShiftMarkerProduct FranklV10ShiftMarkedRows
open FranklV10ShiftSmoothRates FranklV10MaskedCoarsen FranklV10MaskedProduct
noncomputable section
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem rate_pushforward {A B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset A) (p : A→ℝ) (f : A→B) (bit : B→Bool) :
    rate (fiberMass S p f) bit = eventMass S p (fun x => bit (f x)=true) := by
  unfold rate eventMass
  rw [←Finset.sum_filter]
  rw [←Finset.sum_filter]
  exact (fiber_coarsen S p f bit true).symm

theorem marked_law_normalized (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ)
    (b : I→ℝ) (δ : ℝ) (hp : ∑ x∈S,p x=1) :
    ∑ z,markedProbability S p b δ z=1 := by
  unfold markedProbability fiberMass
  rw [sum_fiberwise_of_maps_to (g := fun w : (I→Bool×Bool)×(R→I→Bool) => markRows w.1 w.2)
    (t := Finset.univ) (by intro _ _; simp), Finset.sum_product]
  simp [←mul_sum,hp,marker_law_normalized]

theorem marked_law_zero_off (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ)
    (b : I→ℝ) (δ : ℝ) (z : R→I→Bool×Bool) (hz : z∉markedImage S) :
    markedProbability S p b δ z=0 := by
  unfold markedProbability fiberMass
  apply sum_eq_zero
  intro x hx
  exfalso
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact hz (mem_image.mpr ⟨x,hx,he⟩)

theorem eventMass_eq_rate (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ)
    (hp : ∀ x, x∉S→p x=0) (f : (R→I→Bool)→Bool) :
    eventMass S p (fun w => f w=true)=rate p f := by
  unfold eventMass rate

  apply sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [hp x hx]

theorem marked_law_frequency (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ) (c δ : ℝ)
    (ρ : I→ℝ) (hp : ∑ x∈S,p x=1) (hc : c<1) (hρ : ∀ i,0≤ρ i ∧ ρ i≤c)
    (hfreq : ∀ r i,eventMass S p (fun w => w r i=true)=ρ i)
    (r : R) (i : I) :
    let P := markedProbability S p (fun i => FranklV10ShiftMarkers.bump c (ρ i)) δ
    rate P (fun w => (w r i).1)=c ∧ rate P (fun w => (w r i).2)=c := by
  dsimp only
  unfold markedProbability
  rw [rate_pushforward,rate_pushforward]
  exact FranklV10ShiftMarkedFrequency.marked_rows_frequency_exact S p c δ ρ hp hc hρ hfreq r i

end
end FranklV10ShiftMarkedLaw
#print axioms FranklV10ShiftMarkedLaw.marked_law_normalized
#print axioms FranklV10ShiftMarkedLaw.marked_law_zero_off
#print axioms FranklV10ShiftMarkedLaw.marked_law_frequency
