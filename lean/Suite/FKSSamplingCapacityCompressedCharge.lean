import Suite.FKSSamplingCapacityRunCharge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- Exact output of the ordered-field arithmetic ledger, from the
rational input to the original compressed capacity law. This counts
authored scalar/field operations and separately authored unit queries.
Finite incidence and free-count preprocessing, lookup-table creation,
sorting/copying and code generation are not machine operations in
this ledger; no uniform bit-length claim is encoded by its cost. -/
def capGridRunRationalCompressedCharged (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e ∧ q e≤1) : Option (List (SamplingAtom E)×ℕ)×(ℕ×ℕ) :=
  let m := Fintype.card E
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hD := cap_grid_input_den_pos q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let B := capGridRunIntegerCharged ed (capGridCapacityClip ed cap) D hD x hx
  let input := 8*(m+1)
  match B.1 with
  | none => (none,(input+B.2.1,B.2.2))
  | some P =>
    let cols := (Finset.univ : Finset E).sort (·≤·)
    let A := capGridNormalizedAtoms P
    let C := samplingExecCompressCachedCharged cols (P.length+1) A
    (C.1,(input+B.2.1+C.2+samplingCompressionExtraEnvelope m P.length+2*(P.length+1),
      B.2.2+(P.length+1)*(m+2)*(m+1)))

theorem cap_grid_run_rational_compressed_charged_result
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1) :
    (capGridRunRationalCompressedCharged ed cap q hq).1=
      capGridRunRationalCapacityCompressed ed cap q hq := by
  unfold capGridRunRationalCompressedCharged capGridRunRationalCapacityCompressed
    capGridRunRationalCapacity capGridRunClippedTickets
  dsimp only
  rw [cap_grid_run_integer_charged_result]
  split
  · rename_i hN
    simp [hN]
  · rename_i P hP
    simp only [hP,Option.some_bind,capGridCompressTickets,
      sampling_exec_compress_cached_charged_result,sampling_exec_compress_cached_eq]

def capGridFinalListEnvelope (E V : Type) [Fintype E] [Fintype V] (m : ℕ) : ℕ :=
  capGridBaseListEnvelope (capGridSize V m)+Fintype.card V*Fintype.card E

theorem cap_grid_run_rational_compressed_charged_bound
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let U := capGridFinalListEnvelope E V b
    let C := capGridRunRationalCompressedCharged ed cap q hq
    C.2.1≤8*(m+1)+capGridIntegerScalarEnvelope E V b+
      (U+1)*((m+2)*samplingGaussianLevelBudget (m+1) (m+2) (m+2))+
      samplingCompressionExtraEnvelope m U+2*(U+1) ∧
    C.2.2≤capGridCloneQueryEnvelope V b+(U+1)*(m+2)*(m+1) := by
  intro m b U C
  let k := capGridCapacityClip ed cap
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hD := cap_grid_input_den_pos q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let A := capGridRunIntegerCharged ed k D hD x hx
  have hF := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  have hK := cap_grid_capacity_clip_feasible ed cap D x hx hF
  obtain ⟨ha,hq'⟩ := cap_grid_run_integer_charged_bound ed k D hD x hx hK
  obtain ⟨P,hRun,_,_,hLen,_⟩ := cap_grid_run_integer_tickets_correct ed k D hD x hx hrank hK
  have hA : A.1=some P := (cap_grid_run_integer_charged_result ed k D hD x hx).trans hRun
  have hPL : P.length≤U := by simpa only [U,capGridFinalListEnvelope,capGridBaseListEnvelope,pow_two] using hLen
  let cols := (Finset.univ : Finset E).sort (·≤·)
  let t := samplingExecCompressCachedCharged cols (P.length+1) (capGridNormalizedAtoms P)
  have hCols : cols.length=m := by simp [cols,m]
  have hT : t.2≤(U+1)*((m+2)*samplingGaussianLevelBudget (m+1) (m+2) (m+2)) := by
    have H := sampling_exec_compress_cached_gaussian_charge cols (P.length+1) (capGridNormalizedAtoms P)
    rw [hCols] at H
    refine H.trans ?_
    gcongr
  unfold C capGridRunRationalCompressedCharged
  change ((match A.1 with | none=> _ | some _=> _) :
      Option (List (SamplingAtom E)×ℕ)×(ℕ×ℕ)).2.1≤_ ∧
    ((match A.1 with | none=> _ | some _=> _) :
      Option (List (SamplingAtom E)×ℕ)×(ℕ×ℕ)).2.2≤_
  rw [hA]
  have hEx : samplingCompressionExtraEnvelope m P.length≤samplingCompressionExtraEnvelope m U := by
    unfold samplingCompressionExtraEnvelope
    gcongr
  constructor
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ha _) hT) hEx) (by gcongr)
  · exact Nat.add_le_add hq' (by gcongr)

#print axioms cap_grid_run_rational_compressed_charged_result
#print axioms cap_grid_run_rational_compressed_charged_bound
end FKS
