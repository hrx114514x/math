import Suite.FKSSamplingCapacityChargeSupplement
import Suite.FKSSamplingCapacityCompressedFair

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- One and the same literal deterministic run has exact marginal and
support guarantees, the fixed authored scalar/query budgets and the
polynomial expected number of subsequently drawn fair bits. The cost
model excludes container-level implementation and field bit-cost. -/
theorem cap_grid_rational_expanded_exact_and_charged
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let n := capGridSize V b
    let U := capGridFinalListEnvelope E V b
    let bits := capGridRationalDrawBudget n (samplingInputDenBits q)+samplingCompressionPivotBits m*U
    let C := capGridRunRationalExpandedCharge ed cap q hq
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
  obtain ⟨h1,h2⟩ := cap_grid_run_rational_expanded_charge_bound ed cap q hq hrank hcap
  obtain ⟨L,G,hL,hlength,hLaw,hM,hRest⟩ :=
    cap_grid_run_rational_compressed_exact_fair ed cap q hq hrank hcap
  refine ⟨h1,h2,L,G,?_,hlength,hLaw,hM,?_⟩
  · exact (cap_grid_run_rational_expanded_charge_result ed cap q hq).trans hL
  · simpa only [bits,U,capGridFinalListEnvelope,capGridBaseListEnvelope,pow_two] using hRest

#print axioms cap_grid_rational_expanded_exact_and_charged
end FKS
