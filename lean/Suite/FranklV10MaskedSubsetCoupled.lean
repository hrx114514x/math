import Suite.FranklV10MaskedSubsetSharp
import Suite.FranklV10MaskedDeficitAverage

namespace FranklV10MaskedSubsetCoupled
open Finset FranklV10MaskedConstants FranklV10MaskedSubsetDeficit FranklV10MaskedSubsetSharp
open FranklV10MaskedDeficitAverage
noncomputable section
variable {I W Ω : Type*} [DecidableEq I] [Fintype I]

/-- Exact average deficit charge under any genuine finite joint law of
masks. Uses the all-other-sites mutual information coefficient of (9).
The error probabilities are precisely the probability of excess site
inclusion; the common-threshold process supplies these separately. -/
theorem coupled_mask_subset_deficit
    (S : Finset W) (p : W→ℝ) (f : W→I→Bool)
    (hp : ∀ w∈S,0≤p w) (hP : ∑ w∈S,p w=1)
    (R : Finset Ω) (q : Ω→ℝ) (hq : ∀ ω∈R,0≤q ω)
    (M V : Ω→Finset I) :
    let D := subsetTotalCorrelation S p f
    let cost := fun i => informationWith S p f (Finset.univ.erase i) i
    (∑ ω∈R,q ω*D (M ω))≤(∑ ω∈R,q ω*D (V ω))+
      ∑ i : I,cost i*(∑ ω∈R,if i∈M ω\V ω then q ω else 0) := by
  dsimp only
  apply expected_deficit_bound R q (subsetTotalCorrelation S p f)
    (fun i => informationWith S p f (Finset.univ.erase i) i) M V Finset.univ hq
    (fun _ _ => subset_univ _) (subset_total_correlation_monotone S p f hp hP)
  intro i T hi
  apply sharper_subset_increment S p f hp T (Finset.univ.erase i) i _ hi
  intro j hj
  apply mem_erase.mpr
  exact ⟨fun he => hi (he ▸ hj),mem_univ _⟩

end
end FranklV10MaskedSubsetCoupled
#print axioms FranklV10MaskedSubsetCoupled.coupled_mask_subset_deficit
