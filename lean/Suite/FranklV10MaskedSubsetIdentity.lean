import Suite.FranklV10MaskedSubsetEntropy
import Suite.FranklV10MaskedRegularForecast
import Suite.FranklV10MaskedInfoTheorem

namespace FranklV10MaskedSubsetIdentity
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy FranklV10MaskedWorldExpect
open FranklV10MaskedInfoTheorem FranklV10MaskedInfoCost FranklV10MaskedInfoLocal
open FranklV10MaskedRegularForecast FranklV10MaskedSubsetDeficit FranklV10MaskedSubsetEntropy
noncomputable section
variable {U V : Type*}

def expectedMaskDeficit (X : Words U) (Y : Words V) (n : ℕ) :=
  ∑ u∈X.support,X.mass u*subsetTotalCorrelation Y.support Y.mass
    (fun (v : V) (i : Fin n) => Y.bit v i) (selectedMask X n u)

theorem expected_mask_deficit_is_word_deficit (X : Words U) (Y : Words V) (n : ℕ) :
    expectedMaskDeficit X Y n=expectedDeficit X Y n := by
  unfold expectedMaskDeficit expectedDeficit
  apply sum_congr rfl
  intro u _
  congr 1
  unfold subsetTotalCorrelation
  rw [← mask_entropy_is_subset_entropy]
  congr 1
  unfold selectedMask bitCost siteRate
  rw [sum_filter]

/-- Exact paper identity Δ + E D(M), with no equal-marginal
assumption and the actual selected-subset entropy rather than coding. -/
theorem mask_delta_deficit_identity (X : Words U) (Y : Words V) (n : ℕ) :
    gain X Y n+expectedMaskDeficit X Y n =
      ∑ k : Fin n,siteRate X.support X.mass X.bit k*
        (bitEntropy (siteRate Y.support Y.mass Y.bit k)-
          (∑ v∈Y.support,Y.mass v*bitEntropy (FranklV10MaskedSiteTower.fullForecast Y.support Y.mass Y.bit k v))) := by
  rw [gain_is_entropy_gap,expected_mask_deficit_is_word_deficit]
  unfold expectedDeficit
  simp_rw [mul_sub,sum_sub_distrib]
  rw [expected_rate_cost]
  unfold siteRate
  ring

theorem mask_delta_deficit_regular (X : Words U) (Y : Words V) (n : ℕ) {s t : ℝ}
    (hX : ∀ k : Fin n,siteRate X.support X.mass X.bit k=s)
    (hY : ∀ k : Fin n,siteRate Y.support Y.mass Y.bit k=t) :
    gain X Y n+expectedMaskDeficit X Y n =
      s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n) := by
  rw [mask_delta_deficit_identity]
  simp_rw [hX,hY]
  rw [← mul_sum,sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [full_entropy_chain] <;> rfl

end
end FranklV10MaskedSubsetIdentity
#print axioms FranklV10MaskedSubsetIdentity.mask_delta_deficit_regular
