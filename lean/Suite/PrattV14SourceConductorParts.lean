import Suite.PrattV14SourceBandSmallPart
import Suite.PrattV14SourceBandLargePart

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem sourceSieve_crossing_exists (z : ℝ) (L : ℕ) (hL : 2≤L) (hZ : (L:ℝ)≤z) :
    ∃ T : ℕ, (L:ℝ)≤sourceSieveEndpoint z T ∧ sourceSieveEndpoint z (T+1)<(L:ℝ) := by
  have h2 : (2:ℝ)≤L := by exact_mod_cast hL
  have hz : 0<z := by linarith
  obtain ⟨J,hJ⟩ := sourceSieveEndpoint_eventually_small z
  have H : ∃ k : ℕ, sourceSieveEndpoint z k < (L:ℝ) := ⟨J,hJ.trans_le h2⟩
  let k := Nat.find H
  have hk : 0<k := by
    apply Nat.pos_of_ne_zero
    intro h
    have ht : sourceSieveEndpoint z k<(L:ℝ) := Nat.find_spec H
    rw [h,sourceSieveEndpoint_zero z hz] at ht
    exact (not_lt_of_ge hZ) ht
  refine ⟨k-1, le_of_not_gt (Nat.find_min H (by omega)),?_⟩
  rw [Nat.sub_add_cancel hk]
  exact Nat.find_spec H

theorem sieveDivisor_filteredPrimeFactors_subset {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (hP : ∀ i p,p∈B i→p.Prime)
    (u : UpperSieveChoices B K) (r : ℕ) (hr : r∣upperSieveDenominator u)
    (P : ℕ→Prop) [DecidablePred P] :
    r.primeFactors.filter P ⊆ (upperSieveUnion u).filter P := by
  apply Finset.filter_subset_filter
  have HS : (upperSieveDenominator u).primeFactors=upperSieveUnion u := by
    unfold upperSieveDenominator
    exact Nat.primeFactors_prod (upperSieveUnion_prime hP u)
  rw [← HS]
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans hr,
    (upperSieveDenominator_squarefree hP u).ne_zero⟩

/-- Both sharp manuscript part bounds simultaneously hold for every
    divisor conductor of every actual upper-sieve choice. -/
theorem sourceSieve_conductor_parts (z : ℝ) (L J C : ℕ) (hL : 2≤L) (hZ : (L:ℝ)≤z) :
    ∃ T : ℕ, ∀ (u : UpperSieveChoices (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
      (fun i=>C+i.val)) (r : ℕ), r∣upperSieveDenominator u →
      (r.primeFactors.filter (fun p=>L<p)).card ≤ 2*(C+T)*(T+1) ∧
      Real.log ((∏ p∈r.primeFactors.filter (fun p=>p≤L),p):ℕ) ≤
        8*((C+T:ℕ)+1)*Real.log L := by
  obtain ⟨T,hLow,hHigh⟩ := sourceSieve_crossing_exists z L hL hZ
  have hz : 2≤z := (show (2:ℝ)≤L by exact_mod_cast hL).trans hZ
  refine ⟨T,?_⟩
  intro u r hr
  let hP := actualGeometricBand_prime (sourceSieveEndpoint z) J ⌊z⌋₊
  have hSub1 := sieveDivisor_filteredPrimeFactors_subset hP u r hr (fun p=>L<p)
  have hSub2 := sieveDivisor_filteredPrimeFactors_subset hP u r hr (fun p=>p≤L)
  refine ⟨(Finset.card_le_card hSub1).trans (sourceGeometricSieve_largePart z (by linarith)
    J C T L hHigh.le u),?_⟩
  apply (Real.log_le_log _ _).trans (sourceGeometricSieve_smallPart z hz J C T L hL hLow hHigh u)
  · have H : 0<∏ p∈r.primeFactors.filter (fun p=>p≤L),p :=
      Finset.prod_pos (fun p hp=>(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
    exact_mod_cast H
  · have H : (∏ p∈r.primeFactors.filter (fun p=>p≤L),p) ≤
          ∏ p∈(upperSieveUnion u).filter (fun p=>p≤L),p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hSub2
      intro p hp _
      exact (upperSieveUnion_prime hP u p (Finset.mem_filter.mp hp).1).one_lt.le
    exact_mod_cast H

#print axioms sourceSieve_crossing_exists
#print axioms sourceSieve_conductor_parts
end
end Pratt
