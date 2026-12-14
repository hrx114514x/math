import Suite.FranklV10MaskedSubsetIdentity
import Suite.FranklV10MaskedSubsetCoupled
import Suite.FranklV10MaskedWorldHard

namespace FranklV10MaskedComparedMask
open Finset Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedWorld
open FranklV10MaskedInfoLocal FranklV10MaskedWorldHard FranklV10MaskedSubsetDeficit FranklV10MaskedSubsetIdentity
open FranklV10MaskedSubsetCoupled FranklV10MaskedDeficitAverage
noncomputable section
variable {U V Ω : Type*}

/-- Theorem 2's entropy/deficit comparison before random priority
averaging, for any finite law of coupled masks with the actual first
mask deficit. This includes the sharper information charge of (9). -/
theorem convex_comparison_mask_bound (X : Words U) (Y : Words V) (n : ℕ)
    {s t a b : ℝ} (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ k : Fin n,siteRate X.support X.mass X.bit k=s)
    (ht : ∀ k : Fin n,siteRate Y.support Y.mass Y.bit k=t)
    (R : Finset Ω) (q : Ω→ℝ) (hq : ∀ ω∈R,0≤q ω) (M V' : Ω→Finset (Fin n))
    (hM : (∑ ω∈R,q ω*subsetTotalCorrelation Y.support Y.mass
      (fun (v : V) (i : Fin n) => Y.bit v i) (M ω))=expectedMaskDeficit X Y n) :
    let D := subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
    let C := ∑ i : Fin n,FranklV10MaskedSubsetSharp.informationWith Y.support Y.mass
      (fun (v : V) (j : Fin n) => Y.bit v j) (univ.erase i) i*
      (∑ ω∈R,if i∈M ω\V' ω then q ω else 0)
    base X Y n+maskC a b*max
      (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        (∑ ω∈R,q ω*D (V' ω))-softLoss X Y n a b-tail X Y n b-C) 0≤outEntropy X Y n := by
  dsimp only
  have hD := coupled_mask_subset_deficit Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
    Y.nn Y.prob R q hq M V'
  dsimp only at hD
  rw [hM] at hD
  have hg := mask_delta_deficit_regular X Y n hs ht
  have hh := actual_masked_entropy_smooth X Y n ha ha' hb hb'
  apply le_trans _ hh
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (maskC_nonneg ha ha' hb.le hb')
  apply max_le_max_right
  linarith only [hD,hg]

end
end FranklV10MaskedComparedMask
#print axioms FranklV10MaskedComparedMask.convex_comparison_mask_bound
