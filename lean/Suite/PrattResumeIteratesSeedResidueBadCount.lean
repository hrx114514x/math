import Suite.PrattResumeIteratesDyadicBV
import Suite.PrattResumeIteratesSeedResiduePolyPairs

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyPrimeBadMultipliers (M L : ℕ) : Finset ℕ :=
  (prattSeedPrimeDyad M).filter (fun p=>∃ q∈(p-1).primeFactors,(p-1)/q≤L)

def prattEarlyPrimeGoodMultipliers (M L : ℕ) : Finset ℕ :=
  prattSeedPrimeDyad M \ prattEarlyPrimeBadMultipliers M L

/-- Counts the actual primes in the source's exceptional set, not
merely the number of available small multiplier values. -/
theorem pratt_early_small_multiplier_exception_count :
    ∃ K : ℝ,0<K ∧∀ (M L : ℕ),256≤Real.log (M:ℝ) →
      0<L → (L:ℝ)≤(M:ℝ)^(1/4:ℝ) →
      ((prattEarlyPrimeBadMultipliers M L).card:ℝ)≤
        K*(M:ℝ)/(Real.log (M:ℝ))^2*(1+Real.log (L:ℝ))+2*L := by
  obtain ⟨K,hK,hB⟩ := pratt_early_affine_pair_prefix_poly_cut
  refine ⟨K,hK,?_⟩
  intro M L hM hL hML
  let F (m : ℕ) := (prattLabelAffinePairWindow M m).image (fun q=>m*q+1)
  have hS : prattEarlyPrimeBadMultipliers M L⊆(Finset.Icc 1 L).biUnion F := by
    intro p hp
    simp only [prattEarlyPrimeBadMultipliers,Finset.mem_filter] at hp
    obtain ⟨hp,⟨q,hq,hqL⟩⟩ := hp
    obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp hpI
    obtain ⟨hqP,hqd,hq0⟩ := Nat.mem_primeFactors.mp hq
    let m := (p-1)/q
    have hrec : m*q+1=p := by dsimp only [m]; rw [Nat.div_mul_cancel hqd,Nat.sub_add_cancel hpP.one_lt.le]
    have hm : 0<m := Nat.pos_of_ne_zero (fun H=>by
      rw [H,zero_mul,zero_add] at hrec
      exact hpP.ne_one hrec.symm)
    have hqM : q≤2*M := (Nat.le_of_mem_primeFactors hq).trans ((Nat.sub_le p 1).trans hpu)
    refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hqL⟩,Finset.mem_image.mpr ⟨q,?_,hrec⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos,hqM⟩,hqP,
      by simpa only [hrec] using hpP,by simpa only [hrec] using hpl,by simpa only [hrec] using hpu⟩
  have hN : (prattEarlyPrimeBadMultipliers M L).card≤
      ∑ m∈Finset.Icc 1 L,(prattLabelAffinePairWindow M m).card :=
    (Finset.card_le_card hS).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _=>Finset.card_image_le)))
  exact (Nat.cast_le.mpr hN |>.trans_eq (by push_cast; rfl)).trans (hB M L hM hL hML)

#print axioms pratt_early_small_multiplier_exception_count
end
end Pratt
