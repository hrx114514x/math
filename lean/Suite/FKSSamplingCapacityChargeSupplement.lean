import Suite.FKSSamplingCapacityCompressedCharge
import Suite.FKSSamplingCapacityAnchorOverhead
import Suite.FKSSamplingCapacityCircleOverhead

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridIntegerOverhead (ed : E→Finset V) (cap : V→ℕ)
    (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D) : ℕ :=
  let b := capGridBigOrigin ed x
  capGridCloneOverhead (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD
    (x ∘ b) (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩)+
    match capGridRunMixedBase ed D hD x hx with
    | none => 0
    | some L =>
      let R := commonDen (L.map Prod.fst)
      capGridSingletonSweepOverhead ed cap (capGridSingletonLabels ed) (fun e=>x e*R)
        (capGridVertexOrder V) (capGridLiftTickets D L)

def capGridIntegerOverheadEnvelope (E V : Type) [Fintype E] [Fintype V] (m : ℕ) : ℕ :=
  capGridCloneOverheadEnvelope V m + Fintype.card V*
    capGridSingletonOverheadEnvelope (capGridBaseListEnvelope (capGridSize V m)+
      Fintype.card V*(Fintype.card E+1))

theorem cap_grid_integer_overhead_bound (ed : E→Finset V) (cap : V→ℕ)
    (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    capGridIntegerOverhead ed cap D hD x hx≤capGridIntegerOverheadEnvelope E V
      (capGridBigLabels ed x).length := by
  let b := capGridBigOrigin ed x
  let m := (capGridBigLabels ed x).length
  let S := capGridBaseListEnvelope (capGridSize V m)
  let U := S+Fintype.card V*(Fintype.card E+1)
  have hbv (v : V) : capGridVertexMass (ed ∘ b) (x ∘ b) v≤cap v*D :=
    (Nat.le_add_right _ _).trans ((cap_grid_mixed_load_balance ed x v).trans (hcap v))
  have H := cap_grid_clone_overhead_bound (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD
    (x ∘ b) (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩) cap hbv
  obtain ⟨L,W,hRun,_,_,_,_,_,_,_,hLen,_⟩ :=
    cap_grid_run_mixed_base_correct ed D hD x hx cap hcap
  have hv : (capGridVertexOrder V).length=Fintype.card V := by simp [capGridVertexOrder]
  have hml : (capGridLiftTickets D L).length≤S := by
    simpa only [capGridBaseListEnvelope,pow_two,S,m,capGridLiftTickets,List.length_map] using hLen
  have hSlots (v : V) : (capGridSingletonLabels ed v).length≤Fintype.card E := by
    simp only [capGridSingletonLabels,Finset.length_sort]
    exact Finset.card_le_univ _
  have hC := cap_grid_singleton_sweep_overhead_bound ed cap (capGridSingletonLabels ed)
    (fun e=>x e*commonDen (L.map Prod.fst)) (capGridVertexOrder V) (capGridLiftTickets D L)
    (Fintype.card E) U hSlots (by rw [hv]; exact Nat.add_le_add_right hml _)
  rw [hv] at hC
  unfold capGridIntegerOverhead capGridIntegerOverheadEnvelope
  dsimp only
  rw [hRun]
  exact Nat.add_le_add H hC

/-- Strongest scoped deterministic ledger: the preceding end-to-end
scalar/query trace plus actual stable list-sort comparator evaluations
and endpoint scans. It does not model container allocation, the
representative list behind Finset.sort, structural copying, caching
construction, or the bit-cost of one field operation. -/
def capGridRunRationalExpandedCharge (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e ∧ q e≤1) : Option (List (SamplingAtom E)×ℕ)×(ℕ×ℕ) :=
  let X := capGridRunRationalCompressedCharged ed cap q hq
  let H := capGridIntegerOverhead ed (capGridCapacityClip ed cap)
    (capGridInputDen q) (cap_grid_input_den_pos q) (capGridInputMass q)
    (fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2)
  (X.1,(X.2.1+H,X.2.2))

theorem cap_grid_run_rational_expanded_charge_result (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e ∧ q e≤1) :
    (capGridRunRationalExpandedCharge ed cap q hq).1=capGridRunRationalCapacityCompressed ed cap q hq :=
  cap_grid_run_rational_compressed_charged_result ed cap q hq

theorem cap_grid_run_rational_expanded_charge_bound
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let m := Fintype.card E
    let b := (capGridBigLabels ed (capGridInputMass q)).length
    let U := capGridFinalListEnvelope E V b
    let C := capGridRunRationalExpandedCharge ed cap q hq
    C.2.1≤8*(m+1)+capGridIntegerScalarEnvelope E V b+
      (U+1)*((m+2)*samplingGaussianLevelBudget (m+1) (m+2) (m+2))+
      samplingCompressionExtraEnvelope m U+2*(U+1)+capGridIntegerOverheadEnvelope E V b ∧
    C.2.2≤capGridCloneQueryEnvelope V b+(U+1)*(m+2)*(m+1) := by
  obtain ⟨h,hh⟩ := cap_grid_run_rational_compressed_charged_bound ed cap q hq hrank hcap
  have hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  have hF := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  have hK := cap_grid_capacity_clip_feasible ed cap (capGridInputDen q) (capGridInputMass q) hx hF
  have hExtra := cap_grid_integer_overhead_bound ed (capGridCapacityClip ed cap)
    (capGridInputDen q) (cap_grid_input_den_pos q) (capGridInputMass q) hx hK
  exact ⟨Nat.add_le_add h hExtra,hh⟩

#print axioms cap_grid_run_rational_expanded_charge_result
#print axioms cap_grid_run_rational_expanded_charge_bound
end FKS
