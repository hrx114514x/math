import Suite.PrattV14SourceConductorParts

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem sourceSieve_crossing_size (z : ℝ) (L T : ℕ) (hL : 2≤L)
    (hLow : (L:ℝ)≤sourceSieveEndpoint z T) :
    (2:ℝ)^T≤Real.log z/Real.log (L:ℝ) ∧
      (T:ℝ)≤Real.log (Real.log z/Real.log (L:ℝ))/Real.log 2 := by
  have hlogL : 0<Real.log (L:ℝ) :=
    Real.log_pos (show (1:ℝ)<(L:ℝ) by exact_mod_cast (by omega : 1<L))
  have H := Real.log_le_log (show (0:ℝ)<(L:ℝ) by exact_mod_cast (by omega : 0<L)) hLow
  rw [sourceSieveEndpoint,Real.log_exp] at H
  have HT := (le_div_iff₀ (show (0:ℝ)<(2:ℝ)^T by positivity)).mp H
  have HH : (2:ℝ)^T≤Real.log z/Real.log (L:ℝ) := by
    apply (le_div_iff₀ hlogL).mpr
    simpa [mul_comm] using HT
  refine ⟨HH,?_⟩
  have HLog := Real.log_le_log (show (0:ℝ)<(2:ℝ)^T by positivity) HH
  rw [Real.log_pow] at HLog
  exact (le_div_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mpr HLog

theorem sourceGeometricSieve_conductor_parts_indexed
    (z : ℝ) (L J C : ℕ) (hL : 2≤L) (hZ : (L:ℝ)≤z) :
    ∃ T : ℕ, (2:ℝ)^T≤Real.log z/Real.log (L:ℝ) ∧
      (∀ (u : UpperSieveChoices (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
          (fun i=>C+i.val)) (r : ℕ), r∣upperSieveDenominator u →
        (r.primeFactors.filter (fun p=>L<p)).card ≤ 2*(C+T)*(T+1) ∧
        Real.log ((∏ p∈r.primeFactors.filter (fun p=>p≤L),p):ℕ) ≤
          8*((C+T:ℕ)+1)*Real.log L) := by
  obtain ⟨T,hLow,hHigh⟩ := sourceSieve_crossing_exists z L hL hZ
  have hz : 2≤z := (show (2:ℝ)≤L by exact_mod_cast hL).trans hZ
  refine ⟨T,(sourceSieve_crossing_size z L T hL hLow).1,?_⟩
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

#print axioms sourceSieve_crossing_size
#print axioms sourceGeometricSieve_conductor_parts_indexed
end
end Pratt
