import Suite.FKSSamplingCapacityTerminalCloneReceivers

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- Literal exact nonadaptive run, authored field-scalar and unit-query
charges, fair-bit guarantee, and common width envelopes. The clone
witness is exactly the front unwrapped by the actual run. No adaptive,
container, gcd, or compiled-CPU cost claim is made here. -/
theorem cap_grid_rational_expanded_exact_charged_and_width
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let n := capGridSize V b
    let U := capGridFinalListEnvelope E V b
    let bits := capGridRationalDrawBudget n (samplingInputDenBits q)+samplingCompressionPivotBits m*U
    let C := capGridRunRationalExpandedCharge ed cap q hq
    CapGridActualRationalCloneWidth ed q hq ∧
    (let W := capGridFullTrackedWidth E V n (samplingInputDenBits q)
     let D := capGridInputDen q
     let d := capGridRationalDrawBudget n (samplingInputDenBits q)
     1+Nat.clog 2 b+Nat.clog 2 D≤W ∧
     Nat.clog 2 m+Nat.clog 2 D+
       (capGridBaseListEnvelope n)*capGridCloneBitBudget n (D.log2+1)≤W ∧
     1+2*(d+samplingCompressionPivotBits m*U+samplingCompressionPivotBits m)≤W ∧
     samplingGaussianPolynomialWidth (m+1) (m+2) (m+2)≤W) ∧
    C.2.1≤8*(m+1)+capGridIntegerScalarEnvelope E V b+
      (U+1)*((m+2)*samplingGaussianLevelBudget (m+1) (m+2) (m+2))+
      samplingCompressionExtraEnvelope m U+2*(U+1)+capGridIntegerOverheadEnvelope E V b ∧
    C.2.2≤capGridCloneQueryEnvelope V b+(U+1)*(m+2)*(m+1) ∧
    ∃ L G, C.1=some (L,G) ∧ L.length≤m+1 ∧
      CapSamplingListProbability (CapacityMatching ed cap) L ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      let A := samplingTicketSize L
      let weights := samplingTicketCounts L
      0<A ∧ weights.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ CapacityMatching ed cap M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L weights e:ℝ) / (roundSize A:ℝ)^(k+1)))=
          (rationalDiscount (ed e).card*q e:ℚ)) ∧
      ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(bits:ℝ)*(m+1:ℕ) := by
  intro m b n U bits C
  refine ⟨cap_grid_actual_rational_clone_width ed cap q hq hcap,?_,
    cap_grid_rational_expanded_exact_and_charged ed cap q hq hrank hcap⟩
  obtain ⟨hF,hC,hM,hG,_⟩ := cap_grid_full_width_receivers ed q
  exact ⟨hF,hC,hM,hG⟩

#print axioms cap_grid_rational_expanded_exact_charged_and_width
end FKS
