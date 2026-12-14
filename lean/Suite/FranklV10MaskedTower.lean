import Suite.FranklV10MaskedConstants

namespace FranklV10MaskedTower
open Finset
noncomputable section
variable {I : Type*}

/-- A normalized finite cell cut out by a mask. The ratio of the aggregated
success mass and total mass is the average of all unmasked posteriors. -/
theorem posterior_tower (S : Finset I) (m q : I→ℝ)
    (hm : ∀ i∈S,0≤m i) (hq : ∀ i∈S,0≤q i) (hqm : ∀ i∈S,q i≤m i) :
    (∑ i∈S,m i/(∑ j∈S,m j)*(q i/m i)) =
      (∑ i∈S,q i)/(∑ j∈S,m j) := by
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  by_cases hi₀ : m i=0
  · have hq₀ : q i=0 := le_antisymm (hi₀ ▸ hqm i hi) (hq i hi)
    simp [hi₀,hq₀]
  · have he : m i*(q i/m i)=q i := by field_simp
    calc
      _ = (m i*(q i/m i))/(∑ j∈S,m j) := by ring
      _ = _ := by rw [he]

theorem posterior_normalized (S : Finset I) (m : I→ℝ)
    (hm : ∀ i∈S,0≤m i) (hpos : 0<∑ i∈S,m i) :
    (∀ i∈S,0≤m i/(∑ j∈S,m j)) ∧ (∑ i∈S,m i/(∑ j∈S,m j))=1 := by
  refine ⟨fun i hi => div_nonneg (hm i hi) hpos.le,?_⟩
  rw [← Finset.sum_div,div_self hpos.ne']

theorem posterior_unit {m q : ℝ} (hm : 0≤m) (hq : 0≤q) (hqm : q≤m) :
    q/m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg hq hm,?_⟩
  by_cases h : m=0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne hm (Ne.symm h))).mpr hqm

end
end FranklV10MaskedTower
#print axioms FranklV10MaskedTower.posterior_tower
#print axioms FranklV10MaskedTower.posterior_normalized
