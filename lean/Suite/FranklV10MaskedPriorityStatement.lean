import Suite.FranklV10MaskedPrioritySort
import Suite.FranklV10MaskedPrioritySimpleCost
import Suite.FranklV10MaskedUniformThreshold

namespace FranklV10MaskedPriorityStatement
open Finset Set MeasureTheory FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedPrioritySort FranklV10MaskedPriorityMeasurable
open FranklV10MaskedPriorityTheorem FranklV10MaskedPrioritySimpleCost FranklV10MaskedUniformThreshold
open FranklV10MaskedOrderedThreshold
noncomputable section
variable {U : Type*}

local instance permMeasurableSpace (n : ℕ) : MeasurableSpace (Fin n≃Fin n) := ⊤

/-- Exact full continuously randomized priority bound (5), for two
independent copies of the actual regular input law. This is the
manuscript's simpler per-site entropy charge. Independent ordinary
uniform priorities are sorted by a fixed measurable tie breaker. -/
theorem masked_priority_theorem_two (X : Words U) (n : ℕ) (b₀ : ℝ→ℝ) {s a b : ℝ}
    (hM : Measurable b₀) (hb₀ : ∀ t,0≤b₀ t) (hb₁ : ∀ t,b₀ t≤1)
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s) :
    let μP := Measure.pi (fun _ : Fin n => unitUniform)
    let β := ∫ t,b₀ t ∂unitUniform
    (∫ u,priorityG X X priorityOrder u ∂μP)+maskC a b*max
      (s*((n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n)-
        benchmarkDeficit X (fun _ : Fin n => β)-
        (∫ u,priorityA X X priorityOrder a b u ∂μP)-
        (∫ u,priorityB X X priorityOrder b u ∂μP)-
        (∫ u,prioritySimpleCost X priorityOrder b₀ s u ∂μP)) 0≤outEntropy X X n := by
  dsimp only
  let μP := Measure.pi (fun _ : Fin n => unitUniform)
  have hm : Measurable (priorityOrder (n := n)) := priorityOrder_measurable
  have hh := measurable_integrated_ordered_mask_bound unitUniform X X priorityOrder hm b₀
    hM hb₀ hb₁ ha ha' hb hb' hs hs
  dsimp only at hh
  have hC : (∫ u,priorityC X X priorityOrder b₀ u ∂μP)≤∫ u,prioritySimpleCost X priorityOrder b₀ s u ∂μP :=
    integral_mono (measurable_order_cost_integrable unitUniform X X priorityOrder hm b₀ hM hb₀)
      (measurable_order_simple_cost_integrable unitUniform X priorityOrder hm b₀ s hM hb₀)
      (sharper_cost_le_simple X X priorityOrder b₀ s hs)
  apply le_trans _ hh
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (maskC_nonneg ha ha' hb.le hb')
  apply max_le_max_right
  exact sub_le_sub_left hC _

end
end FranklV10MaskedPriorityStatement
#print axioms FranklV10MaskedPriorityStatement.masked_priority_theorem_two
