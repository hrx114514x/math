import Suite.FKSGroupGainUpperAggregate
import Suite.FKSGroupGainReserveDecompose

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_actual_nu_sum (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :
    (∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),twowayHighNu ed h τ s t C)=
    gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t := by
  have H := actual_netLinkBudget_sum ed (priceHigh h τ s) (priceHigh h τ t)
  change (∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),twowayHighNu ed h τ s t C)=_ at H
  rw [H]
  let H := priceHigh h τ Finset.univ
  have ha : priceHigh h τ s=s∩H := gain_high_cut_as_inter h τ s
  have hb : priceHigh h τ t=t∩H := gain_high_cut_as_inter h τ t
  rw [ha,hb]
  unfold gainComponentNuTotal gainLinkCount netLinkBudget
  have HE (f : E) : ((blockers ed (s∩H) f).card:ℝ)=∑ e∈s∩H,touchReal ed e f := by
    unfold blockers touchReal
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro e _
    by_cases HD : Disjoint (ed e) (ed f)
    · simp [HD,HD.symm]
    · have HD' : ¬Disjoint (ed f) (ed e) := fun HH=>HD HH.symm
      simp [HD,HD']
  have Hsum : (∑ e∈t∩H,((blockers ed (s∩H) e).card:ℝ)) =
      ∑ e∈t∩H,∑ f∈s∩H,touchReal ed f e :=
    Finset.sum_congr rfl (fun e _=>HE e)
  change 2*(∑ e∈s∩H,∑ f∈t∩H,touchReal ed e f)-((s∩H).card+(t∩H).card)=
    2*(∑ e∈t∩H,((blockers ed (s∩H) e).card:ℝ))-(s∩H).card-(t∩H).card
  rw [Hsum]
  rw [Finset.sum_comm]
  ring

theorem gain_pair_margin_finite_sum (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (Bad : Finset E→Prop) (s t : Finset E) (off : highComponentVertex h τ s t→ℝ)
    (cost : highComponentType ed h τ s t→ℝ)
    (H : ∀ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
      let a := priceHigh h τ s
      let b := priceHigh h τ t
      let v : ℝ := (actualComponentVertices ed a b C).card
      let ν := twowayHighNu ed h τ s t C
      let dty := C∈actualDirtyComponents ed h τ σ Bad s t
      let bd := samplingSmallBoundary ed h τ σ ℓ s t off C
      let b₄ := SamplingB4StructuralShape ed a b C
      let b₆ := SamplingB6PossibleZeroShape ed h a b C
      let J := SamplingJSingle ed a b C
      (samplingLedgerP v ν dty bd b₄ b₆+samplingLedgerP₀ v ν dty)/20000+
        samplingLedgerJ dty J/16-2*samplingLedgerD₀ dty-2*samplingLedgerD₁ dty bd ≤ ν-cost C) :
    (∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),cost C)+
      gainSamplingPairMargin (samplingActualPairMarkStats ed h τ σ ℓ Bad s t off)≤
      gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t := by
  have HC := Finset.sum_le_sum H
  simp_rw [div_eq_inv_mul] at HC
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at HC
  rw [gain_actual_nu_sum] at HC
  unfold gainSamplingPairMargin samplingActualPairMarkStats
  simp_rw [div_eq_inv_mul]
  linarith only [HC]

#print axioms gain_actual_nu_sum
#print axioms gain_pair_margin_finite_sum
end
end FKS
