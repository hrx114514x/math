import Suite.PrattResumeLabelMarkedTransferWithRepetitions
import Suite.PrattResumeLabelBandRepeatRate

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- All marked cofactors on the actual source dyad, including those with
repeated band factors. The only hypothesis beyond the source parameter
constraints is the exact external H. This is not the unmarked comparison
or the Cramér model main term. -/
theorem pratt_label_dyadic_marked_discrepancy_from_H (H : PrattLabelsExternalH)
    (C θ κ A : ℝ) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,1≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      |∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
        (W d*prattLabelDyadicDifference X (U^B) (d*m+1))*
          prattLabelMarkedIndicator C κ U S k m|≤K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ :=
    pratt_label_dyadic_marked_transfer_with_repetitions H C θ κ A hC hθ hθ' hκ hκ' hA
  let D := 8*(2+Real.exp 8*(1+B))
  have hD : 0<D := by
    have := zero_le_one.trans hB
    unfold D
    positivity
  refine ⟨k,hk,B,K+D,hB,add_pos hK hD,?_⟩
  filter_upwards [HH,pratt_label_dyadic_band_repeat_rate C κ A B hC hκ hA hB] with X HX HR
  dsimp only
  intro S hS W hW
  exact (HX S hS W hW).trans ((add_le_add_left (HR S W hW) _).trans_eq (by unfold D; ring))

#print axioms pratt_label_dyadic_marked_discrepancy_from_H
end
end Pratt
