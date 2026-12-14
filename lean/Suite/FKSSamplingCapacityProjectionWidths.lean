import Suite.FKSSamplingCapacityMixedBaseGrid
import Suite.FKSSamplingNestedDecompositionWidth
import Suite.FKSSamplingPlaneRestoreWidth

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4000000

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- Projection is the literal list map on matching labels. It does not
perform arithmetic on masses. The projected law on the original labels
therefore has the ordinary clone output's same width, not merely the
same distribution up to re-aggregation. -/
theorem cap_grid_mixed_projection_width
    (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let n := capGridSize V (capGridBigLabels ed x).length
    let bits := capGridCloneBitBudget n (D.log2+1)
    ∃ L,capGridRunMixedBase ed D hD x hx=some L ∧
      ∀ a∈L,samplingRationalBitsBox ((2:ℤ)^bits) a.1 := by
  intro n bits
  obtain ⟨L,S,hRun,hValid,_,_,hMass,hS,hSB,hGrid,_,_,_⟩ :=
    cap_grid_run_mixed_base_grid ed D hD x hx cap hcap
  have hS' : S≤2^bits :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mpr hSB
  refine ⟨L,hRun,?_⟩
  intro a ha
  obtain ⟨z,hz⟩ := hGrid a ha
  have hQ : (S:ℚ)≠0 := by exact_mod_cast hS.ne'
  exact sampling_box_of_unit_grid (S:ℤ) z _ a.1 (by exact_mod_cast hS)
    (by exact_mod_cast hS')
    (by rw [Int.cast_natCast]; exact (eq_div_iff hQ).mpr hz)
    (hValid a ha).1
    ((sampling_one_weight_le_total (fun b hb=>(hValid b hb).1) a ha).trans hMass.le)

#print axioms cap_grid_mixed_projection_width
end FKS
