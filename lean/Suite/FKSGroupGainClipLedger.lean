import Suite.FKSGroupGainClipExternal
import Suite.FKSGroupGainActivationClip

namespace FKS
noncomputable section

/-- The unchanged strict reserve thresholds after applying the factor 0.99
to the two bottleneck rank patterns from the robust comparison. -/
theorem gain_reduced_static_reserve_thresholds :
    (1/16:ℝ) < (99/100)*((discount 4)/(discount 5)+(discount 5)/(discount 4)-2) ∧
    (1/21:ℝ) < (99/100)*((discount 2)/(discount 5)+(discount 5)/(discount 2)-3) := by
  norm_num [discount,rankFactor]

/-- Numerical combination of the symmetric energy, pivot, activation,
and external clipping losses. This is the ledger arithmetic, with
the underlying cost comparison explicitly a premise. -/
theorem gain_clip_ledger_120 (E_z E_w D cost baseL baseR actL actR extL extR : ℝ)
    (hD : 0≤D) (hE : E_z-E_w≤2*D)
    (hbL : baseL≤D/3) (hbR : baseR≤D/3)
    (haL : actL≤26*D) (haR : actR≤26*D)
    (heL : extL≤3*D) (heR : extR≤3*D)
    (hc : 2*E_w-baseL-baseR-actL-actR-extL-extR≤cost) :
    2*E_z-120*D≤cost := by
  linarith only [hD,hE,hbL,hbR,haL,haR,heL,heR,hc]

#print axioms gain_reduced_static_reserve_thresholds
#print axioms gain_clip_ledger_120
end
end FKS
