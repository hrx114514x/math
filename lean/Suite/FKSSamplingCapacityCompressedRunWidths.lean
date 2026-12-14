import Suite.FKSSamplingCapacityCompressRun
import Suite.FKSSamplingCapacityCompressWidths
import Suite.FKSSamplingCapacityRationalGrid

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- Before each literal cached compression circuit, every retained
mass is on an explicit grid with the same global bit bound. The
outgoing ratios, products and raw reweighted masses (including those
subsequently filtered out) obey the accompanying box estimate. -/
theorem cap_grid_compression_tickets_intermediate_width
    (P : List (ℕ×Finset E)) (ok : Finset E→Prop)
    (hP : 0<capGridTicketMass P) (hOK : ∀ a∈P,ok a.2)
    (d : ℕ) (hD : Nat.clog 2 (capGridTicketMass P)≤d) :
    let m := Fintype.card E
    let cols := (Finset.univ : Finset E).sort (·≤·)
    let bit := d+samplingCompressionPivotBits m*P.length
    let W := (2:ℤ)^(1+2*(bit+samplingCompressionPivotBits m))
    ∀ R∈samplingExecCompressionRoots cols (P.length+1) (capGridNormalizedAtoms P),
      (∀ a∈R,samplingRationalBitsBox ((2:ℤ)^bit) a.1) ∧
      (m+1<R.length →
        let A := R.take (m+2)
        ∀ z : Fin A.length→ℚ,
          samplingExecCircuitCached cols (fun j=>(A.get j).2)=some z →
          let w (j : Fin A.length) := (A.get j).1
          let u := samplingIntegralCircuit z
          let C := samplingCircuitCandidates w u
          (∀ a∈C,samplingRationalBitsBox W a.2) ∧
            ∀ p,samplingOrderedMin C=some p → ∀ j,
              samplingRationalBitsBox W (p.2*(u j:ℚ)) ∧
              samplingRationalBitsBox W (w j-p.2*(u j:ℚ))) := by
  intro m cols bit W R hR
  have hc (e : E) : e∈cols := by simp [cols]
  let L := capGridNormalizedAtoms P
  have hLen : L.length=P.length := by simp [L,capGridNormalizedAtoms]
  obtain ⟨hLaw,hGrid⟩ := cap_grid_ticket_normalized_law P ok hP hOK
  obtain ⟨hRL,F,hF,hFB,hRG⟩ :=
    cap_sampling_exec_compression_roots_grid cols hc ok (P.length+1) L (capGridTicketMass P)
      hLaw hP (by omega) hGrid R hR
  have hFP : F≤2^(samplingCompressionPivotBits m*P.length) := by
    refine hFB.trans ?_
    rw [hLen,pow_mul]
    exact Nat.pow_le_pow_left (sampling_circuit_pivot_power_two m) _
  have hWP : capGridTicketMass P≤2^d := (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mpr hD
  let D := capGridTicketMass P*F
  have hWB : D≤2^bit := by
    unfold D bit
    rw [pow_add]
    exact Nat.mul_le_mul hWP hFP
  have hPos : 0<D := Nat.mul_pos hP hF
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨k,hk⟩ := hRG a ha
    have hQ : (D:ℚ)≠0 := by exact_mod_cast hPos.ne'
    exact sampling_box_of_unit_grid (D:ℤ) k _ a.1 (by exact_mod_cast hPos) (by exact_mod_cast hWB)
      (by rw [Int.cast_natCast]; exact (eq_div_iff hQ).mpr hk)
      (hRL.1 a ha).1
      ((sampling_one_weight_le_total (fun b hb=>(hRL.1 b hb).1) a ha).trans hRL.2.le)
  · intro h
    exact cap_sampling_cached_compression_prefix_numeric_width ok cols hc R D bit hPos hWB hRL hRG h

#print axioms cap_grid_compression_tickets_intermediate_width
end FKS
