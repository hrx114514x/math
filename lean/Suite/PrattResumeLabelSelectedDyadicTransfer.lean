import Suite.PrattResumeLabelMarkedAggregate
import Suite.PrattResumeLabelMarkedActualReindex

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual original (d,m,a)-side marked discrepancy, with arbitrary bounded
weights and an explicit Hughes hypothesis. -/
theorem pratt_label_dyadic_selected_transfer_from_H (H : PrattLabelsExternalH)
    (C θ κ A : ℝ) (hC : 2≤C) (hθ : 0<θ) (hθ' : θ<1/2)
    (hκ : 0<κ) (hκ' : κ<min θ ((1-2*θ)/3)) (hA : 0<A) :
    ∃ k : ℕ,1≤k ∧ ∃ B K : ℝ,1≤B ∧ 0<K ∧
      ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      ∀ W : ℕ→ℝ, ∀ ρ : Finset ℕ → ℕ → ℝ,
      (∀ d,|W d|≤U^3) → (∀ T v,|ρ T v|≤1) →
      |∑ T∈S.powersetCard k,∑ d∈Finset.Icc 1 (2*X),∑ m∈Finset.Icc 1 (2*X),
        ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
        W d*ρ T (m/a)*prattLabelDyadicDifference X (U^B) (d*m+1)|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨k,hk,B,K,hB,hK,HH⟩ := pratt_label_marked_aggregate_from_H H C θ κ A
    hC hθ hθ' hκ hκ' hA
  refine ⟨k,hk,B,K,hB,hK,?_⟩
  filter_upwards [HH] with X HX
  dsimp only
  intro S hS W ρ hW hρ
  simp_rw [pratt_label_marked_actual_reindex C κ X _ ((Real.log (X:ℝ))^B) W]
  exact HX S hS W ρ hW hρ

#print axioms pratt_label_dyadic_selected_transfer_from_H
end
end Pratt
