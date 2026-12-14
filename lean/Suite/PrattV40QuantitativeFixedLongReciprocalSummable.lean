import Suite.PrattV40QuantitativeFixedLongPowerPrimeHeight
import Suite.PrattV40QuantitativeSourceLongPrimeReciprocalDyad
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

/-- The final §10 consequence: reciprocal sum of actual primes whose
actual Pratt height is at least a log p converges. -/
theorem source_tall_prime_reciprocal_summable (a : ℝ) (ha : 0<a) :
    Summable (fun p : ℕ=>if p.Prime ∧ a*Real.log (p:ℝ)≤Pratt.height p then 1/(p:ℝ) else 0) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := source_prime_height_power_saving a ha
  obtain ⟨U₀,HU₀⟩ := eventually_atTop.1 H
  let U := max 1 U₀
  let E (p : ℕ) := p.Prime ∧ a*Real.log (p:ℝ)≤Pratt.height p
  let B := ∑ p∈Finset.range (U+1),1/(p:ℝ)
  let A := C*(2:ℝ)^(1-δ)*(U:ℝ)^(-δ)/(1-Real.exp (-δ*Real.log 2))
  apply summable_of_sum_le (c:=B+A) (fun p=>by split_ifs <;> positivity)
  intro F
  let S := F.filter E
  let P := S.filter (fun p=>p≤U)
  let Q := S.filter (fun p=>U<p)
  have hP : (∑ p∈P,1/(p:ℝ))≤B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    · intro p _ _
      positivity
  have hQ : (∑ p∈Q,1/(p:ℝ))≤A := by
    have hU : 0<U := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hCount (N : ℕ) (hN : U≤N) : ((Q.filter (fun p=>p≤N)).card:ℝ)≤C*(N:ℝ)^(1-δ) := by
      have hSub : Q.filter (fun p=>p≤N)⊆sourcePrimeHeightExceptional N a := by
        intro p hp
        obtain ⟨hp,hle⟩:=Finset.mem_filter.mp hp
        have hE : E p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hE⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (HU₀ N ((le_max_right _ _).trans hN))
    exact source_dyadic_count_to_reciprocal Q U hU δ C hδ hC.le (fun p hp=>(Finset.mem_filter.mp hp).2) hCount
  rw [← Finset.sum_filter]
  have hEq := Finset.sum_filter_add_sum_filter_not S (fun p=>p≤U) (fun p : ℕ=>1/(p:ℝ))
  change (∑ p∈S, 1/(p:ℝ)) ≤ B+A
  rw [←hEq]
  have hQeq : S.filter (fun p=>¬p≤U)=Q := by
    ext p
    simp [Q,not_le]
  rw [hQeq]
  exact add_le_add hP hQ

#print axioms source_tall_prime_reciprocal_summable
end
end QuantitativePratt
