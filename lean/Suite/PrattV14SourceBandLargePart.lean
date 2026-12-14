import Suite.PrattV14SourceGeometricSieve
import Suite.PrattV14SieveRestrictedSupport

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

/-- The actual large-prime part only uses bands up to the crossing,
    hence contains ≤2(C+T)(T+1) primes. -/
theorem sourceGeometricSieve_largePart (z : ℝ) (hz : 1≤z) (J C T L : ℕ)
    (hHigh : sourceSieveEndpoint z (T+1)≤(L:ℝ))
    (u : UpperSieveChoices (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
      (fun i=>C+i.val)) :
    ((upperSieveUnion u).filter (fun p=>L<p)).card ≤ 2*(C+T)*(T+1) := by
  classical
  let B := actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊
  let I := (Finset.univ : Finset (Fin J)).filter (fun i=>∃ p∈B i,L<p)
  have hi (i : Fin J) (h : i∈I) : i.val≤T := by
    obtain ⟨p,hp,hL⟩ := (Finset.mem_filter.mp h).2
    have hB := (Finset.mem_filter.mp hp).2.2
    by_contra H
    have H' : T+1 ≤ i.val := by omega
    have hUL : sourceSieveEndpoint z i.val≤(L:ℝ) :=
      (sourceSieveEndpoint_antitone z hz H').trans hHigh
    have hLT : (L:ℝ)<p := by exact_mod_cast hL
    exact (not_lt_of_ge (hB.trans hUL)) hLT
  have hcard : I.card≤T+1 := by
    rw [← Finset.card_range (T+1)]
    exact Finset.card_le_card_of_injOn Fin.val (fun i hi'=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hi i hi')))
      (fun _ _ _ _ H=>Fin.ext H)
  have hA := upperSieveLargePart_card_support L u
  change _ ≤ ∑ i∈I,2*(C+i.val) at hA
  calc
    _ ≤ ∑ i∈I,2*(C+i.val) := hA
    _ ≤ ∑ _i∈I,2*(C+T) := Finset.sum_le_sum (fun i hi'=>by have := hi i hi'; omega)
    _ = 2*(C+T)*I.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

#print axioms sourceGeometricSieve_largePart
end
end Pratt
