import Suite.FranklV10MaskedBase
import Suite.FranklV10MaskedTower

namespace FranklV10MaskedCondition
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedBase FranklV10MaskedTower
noncomputable section

/-- Conditioning by a fine partition can only reduce the conditional entropy
of a binary outcome. The statement uses arbitrary genuine finite cell
masses, including zero-mass fine cells and a zero-mass coarse cell. -/
theorem entropy_refining_binary {I : Type*} (S : Finset I) (m q : I→ℝ)
    (hm : ∀ i∈S,0≤m i) (hq : ∀ i∈S,0≤q i) (hqm : ∀ i∈S,q i≤m i) :
    (∑ i∈S,m i*bitEntropy (q i/m i))≤
      (∑ i∈S,m i)*bitEntropy ((∑ i∈S,q i)/(∑ i∈S,m i)) := by
  let t := ∑ i∈S,m i
  have ht : 0≤t := sum_nonneg hm
  by_cases ht₀ : t=0
  · have hzero (i : I) (hi : i∈S) : m i=0 :=
      le_antisymm ((single_le_sum hm hi).trans (le_of_eq ht₀)) (hm i hi)
    change (∑ i∈S,m i*bitEntropy (q i/m i))≤t*_
    rw [ht₀,zero_mul]
    exact le_of_eq (sum_eq_zero (fun i hi => by simp [hzero i hi]))
  · have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm ht₀)
    obtain ⟨hwn,hwt⟩ := posterior_normalized S m hm ht'
    have hp := posterior_tower S m q hm hq hqm
    have hv (i : I) (hi : i∈S) := posterior_unit (hm i hi) (hq i hi) (hqm i hi)
    have hJ := bit_entropy_concave.le_map_sum hwn hwt hv
    simp only [smul_eq_mul] at hJ
    rw [hp] at hJ
    have hJ' := mul_le_mul_of_nonneg_left hJ ht
    change t*(∑ i∈S,m i/t*bitEntropy (q i/m i))≤t*bitEntropy ((∑ i∈S,q i)/t) at hJ'
    rw [mul_sum] at hJ'
    have hterm (i : I) : t*(m i/t*bitEntropy (q i/m i))=
      m i*bitEntropy (q i/m i) := by field_simp [ht₀]
    simpa only [hterm] using hJ'

end
end FranklV10MaskedCondition
#print axioms FranklV10MaskedCondition.entropy_refining_binary
