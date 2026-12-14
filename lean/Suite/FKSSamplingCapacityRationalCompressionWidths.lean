import Suite.FKSSamplingCapacityCompressedRunWidths
import Suite.FKSSamplingCapacityCompressedCharge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- A uniform bit bound for the actual non-Gaussian arithmetic in
every compression round of the original rational capacity algorithm.
The integer grid used to enter compression is computed from the
actual ordinary clone law, including all circle passes. Gaussian
matrix entries themselves are governed by the separate cached
Gaussian width theorem. -/
theorem cap_grid_rational_compressor_width
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let n := capGridSize V b
    let U := capGridFinalListEnvelope E V b
    let d := capGridRationalDrawBudget n (samplingInputDenBits q)
    let bit := d+samplingCompressionPivotBits m*U
    let W := (2:ℤ)^(1+2*(bit+samplingCompressionPivotBits m))
    ∃ P, capGridRunRationalCapacity ed cap q hq=some P ∧
      let cols := (Finset.univ : Finset E).sort (·≤·)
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
  intro m b n U d bit W
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let k := capGridCapacityClip ed cap
  have hD := cap_grid_input_den_pos q
  have hF := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  have hK := cap_grid_capacity_clip_feasible ed cap D x hx hF
  obtain ⟨P,hRun,hP,hFeas,hLen,_⟩ := cap_grid_run_integer_tickets_correct ed k D hD x hx hrank hK
  change capGridRunRationalCapacity ed cap q hq=some P at hRun
  obtain ⟨P',hR',_,_,hBW,_⟩ :=
    cap_grid_run_rational_capacity_draw_budget ed cap q hq hrank hcap
  have hEq : P'=P := Option.some.inj (hR'.symm.trans hRun)
  subst P'
  have hU : P.length≤U := by
    simpa only [U,capGridFinalListEnvelope,capGridBaseListEnvelope,pow_two] using hLen
  have hB : d+samplingCompressionPivotBits m*P.length≤bit :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _
  have hW : (2:ℤ)^(1+2*(d+samplingCompressionPivotBits m*P.length+samplingCompressionPivotBits m))≤W := by
    unfold W
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hMassB : (2:ℤ)^(d+samplingCompressionPivotBits m*P.length)≤(2:ℤ)^bit :=
    pow_le_pow_right₀ (by norm_num) hB
  refine ⟨P,hRun,?_⟩
  intro cols R hR
  -- The local let binder is fixed by the original compressor order.
  obtain ⟨hMass,hA⟩ :=
    cap_grid_compression_tickets_intermediate_width P (CapacityMatching ed k) hP hFeas d hBW R hR
  refine ⟨fun a ha=>sampling_rat_box_mono _ (hMass a ha) hMassB,?_⟩
  intro h A z hz w u C
  obtain ⟨ha,hh⟩ := hA h z hz
  exact ⟨fun a ha'=>sampling_rat_box_mono _ (ha a ha') hW,
    fun p hp j=>⟨sampling_rat_box_mono _ (hh p hp j).1 hW,
      sampling_rat_box_mono _ (hh p hp j).2 hW⟩⟩

#print axioms cap_grid_rational_compressor_width
end FKS
