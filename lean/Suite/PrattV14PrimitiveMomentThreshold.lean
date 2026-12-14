import Suite.PrattV14FrequencySharedModuli
import Suite.PrattV14MomentPrimitiveSelected

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sharedPrimeSet_eq_source (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (i : ι) :
    sharedPrimeSet r T i =
      (r i).primeFactors.filter (fun p=>∃ j∉T,p∈(r j).primeFactors) := by
  classical
  ext p
  change p∈(r i).primeFactors.filter (outsidePrimeOccurrence r T) ↔ _
  simp only [Finset.mem_filter,outsidePrimeOccurrence]
  constructor
  · rintro ⟨hi,j,hj,hd⟩
    exact ⟨hi,j,hj,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hi,hd,
      denom_ne_zero hD (hr j)⟩⟩
  · rintro ⟨hi,j,hj,hp⟩
    exact ⟨hi,j,hj,Nat.dvd_of_mem_primeFactors hp⟩

/-- Actual primitive congruence guarantees a set of at least half the
    slots whose literal shared moduli all clear B whenever r_i≥B². -/
theorem actualPrimitiveMoment_threshold_selected (D : ℕ) (hD : Squarefree D) (r a : ι→ℕ)
    (hr : ∀ i,r i∣D) (ha : ∀ i,(a i).Coprime (r i))
    (hc : D∣∑ i,a i*(D/r i)) (B : ℝ) (hB : 0≤B) (hR : ∀ i,B^2≤r i) :
    ∃ T : Finset ι,Fintype.card ι≤2*T.card ∧
      ∀ i∈T,B≤sharedFrequencyModulus r T i := by
  obtain ⟨T,HT,Hd⟩ := primitive_frequency_selected_divisors D hD r a hr ha hc
  refine ⟨T,HT,?_⟩
  intro i hi
  have H := Hd i hi
  rw [← sharedPrimeSet_eq_source D hD r hr T i] at H
  have H' : B^2≤(sharedFrequencyModulus r T i:ℝ)^2 :=
    (hR i).trans (by exact_mod_cast H)
  nlinarith [sq_nonneg (B-(sharedFrequencyModulus r T i:ℝ)),
    show 0≤(sharedFrequencyModulus r T i:ℝ) by positivity]

#print axioms actualPrimitiveMoment_threshold_selected
end
end Pratt
