import Suite.PrattResumeIteratesSeedFixedBonferroni

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

theorem pratt_seed_chain_concat {q r p d k : ℕ}
    (h₁ : PrimeChain q r d) (h₂ : PrimeChain r p k) : PrimeChain q p (d+k) := by
  induction h₁ with
  | empty => simpa using h₂
  | @descend q a r j hqa h₁ ih =>
    rw [Nat.succ_add]
    exact PrimeChain.descend hqa (ih h₂)

theorem pratt_seed_at_concat (X j k q p : ℕ) (e : PrattIteratesSeedChoice)
    (hK : k<j) (hS : PrattIteratesSeedAt X e (j-k) q)
    (hC : PrimeChain q p k) : PrattIteratesSeedAt X e j p := by
  obtain ⟨i,hi,hr⟩ := hS
  refine ⟨i,hi,?_⟩
  have H := pratt_seed_chain_concat hr hC
  simpa only [show (j-k)-1+k=j-1 by omega] using H

/-- Preserve the common actual chosen stripe throughout a fixed-K
spread. The exact observed main minus true pair collisions is a
lower bound on actual success at the original target depth j. -/
theorem pratt_fixed_spread_stripe_induction_count (X j k M : ℕ) (A : Finset ℕ)
    (θ : ℝ) (e : PrattIteratesSeedChoice) (hk : k<j)
    (hA : ∀ q∈A,PrattIteratesSeedAt X e (j-k) q) :
    (∑ p∈prattSeedPrimeDyad M,((prattFixedSpreadWords A θ k p).card:ℝ)) -
      (∑ p∈prattSeedPrimeDyad M,(((prattFixedSpreadWords A θ k p).offDiag.card):ℝ))/2 ≤
      (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e j p)).card:ℝ) := by
  apply (pratt_fixed_spread_exact_dyad_bonferroni M k A θ).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hP,q,hq,hC⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,pratt_seed_at_concat X j k q p e hk (hA q hq) hC⟩

#print axioms pratt_fixed_spread_stripe_induction_count
end
end Pratt

