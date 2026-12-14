import Suite.FKSSamplingCapacityCloneCharge
import Suite.FKSSamplingCapacitySingletonCharge
import Suite.FKSSamplingCapacityIntegerGrid
import Suite.FKSSamplingCapacityCompressRun

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridRunMixedBaseCharged (ed : E→Finset V) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D) :
    Option (List (SamplingAtom E))×(ℕ×ℕ) :=
  let b := capGridBigOrigin ed x
  let B := capGridRunNonSingletonCharged (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD
    (x ∘ b) (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩)
  (B.1.map (capacityProjectedList b),B.2)

theorem cap_grid_run_mixed_base_charged_result
    (ed : E→Finset V) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D) :
    (capGridRunMixedBaseCharged ed D hD x hx).1=capGridRunMixedBase ed D hD x hx := by
  simp only [capGridRunMixedBaseCharged,capGridRunMixedBase,cap_grid_run_non_singleton_charged_result]

def capGridBaseListEnvelope (n : ℕ) : ℕ :=
  (n+1)*(1+samplingExplicitFuel n+n+n*n)+n

def capGridCloneScalarEnvelope (V : Type) [Fintype V] (m : ℕ) : ℕ :=
  let n := capGridSize V m
  let S := capGridBaseListEnvelope n
  m*(2*m*(m+6)+2)+Fintype.card V*m^2*(10*m+2*m*(5*m+3)+6)+
      (Fintype.card V*m^2)*(Fintype.card V*(4*m))+
      ((n+1)*((n+1)*(n*samplingGaussianLevelBudget (n+n) n n))+
        samplingDecomposeExtraEnvelope n (n+n)+(n+1)*samplingBasicRatEnvelope n+
        S+n*(2*S+1))

def capGridCloneQueryEnvelope (V : Type) [Fintype V] (m : ℕ) : ℕ :=
  let n := capGridSize V m
  let S := capGridBaseListEnvelope n
  Fintype.card V*m^3+((n+1)*samplingBasicQueryEnvelope n (n+n)+n*n*(S+1))

theorem cap_grid_run_mixed_base_charged_bound
    (ed : E→Finset V) (D : ℕ) (hD : 0<D) (x : E→ℕ) (hx : ∀ e,x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let m := (capGridBigLabels ed x).length
    let B := capGridRunMixedBaseCharged ed D hD x hx
    B.2.1≤capGridCloneScalarEnvelope V m ∧ B.2.2≤capGridCloneQueryEnvelope V m := by
  let b := capGridBigOrigin ed x
  have hbv (v : V) : capGridVertexMass (ed ∘ b) (x ∘ b) v≤cap v*D :=
    (Nat.le_add_right _ _).trans ((cap_grid_mixed_load_balance ed x v).trans (hcap v))
  exact cap_grid_run_non_singleton_charged_bound (ed ∘ b)
    (fun e=>(cap_grid_big_rank_pos ed x e).1) D hD (x ∘ b)
    (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩) cap hbv

/-- Same uncompressed output, resident allocation / ordinary solver /
actual circle membership ledgers; the simple input/output denominator
products use the displayed scalar allowance with shared denominator. -/
def capGridRunIntegerCharged (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D)
    (x : E→ℕ) (hx : ∀ e,x e≤D) :
    Option (List (ℕ×Finset E))×(ℕ×ℕ) :=
  let B := capGridRunMixedBaseCharged ed D hD x hx
  match B.1 with
  | none => (none,B.2)
  | some L =>
    let R := commonDen (L.map Prod.fst)
    let W := D*R
    let M := L.map (fun a=>(capGridRationalNumerator W a.1,a.2))
    let T := capGridSingletonSweepCharged ed cap (capGridSingletonLabels ed) (fun e=>x e*R)
      (capGridVertexOrder V) M
    (some T.1,(B.2.1+T.2+10*(L.length+Fintype.card E+1),B.2.2))

theorem cap_grid_run_integer_charged_result (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D)
    (x : E→ℕ) (hx : ∀ e,x e≤D) :
    (capGridRunIntegerCharged ed cap D hD x hx).1=capGridRunIntegerTickets ed cap D hD x hx := by
  unfold capGridRunIntegerCharged capGridRunIntegerTickets
  dsimp only
  rw [cap_grid_run_mixed_base_charged_result]
  cases capGridRunMixedBase ed D hD x hx
  · rfl
  · simp only [cap_grid_singleton_sweep_charged_result]
    rfl

def capGridIntegerScalarEnvelope (E V : Type) [Fintype E] [Fintype V] (m : ℕ) : ℕ :=
  let S := capGridBaseListEnvelope (capGridSize V m)
  let U := S+Fintype.card V*(Fintype.card E+1)
  capGridCloneScalarEnvelope V m+Fintype.card V*(U*(Fintype.card E*(2*Fintype.card E+6)))+
    10*(S+Fintype.card E+1)

theorem cap_grid_run_integer_charged_bound
    (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D) (x : E→ℕ)
    (hx : ∀ e,x e≤D) (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let m := (capGridBigLabels ed x).length
    let T := capGridRunIntegerCharged ed cap D hD x hx
    T.2.1≤capGridIntegerScalarEnvelope E V m ∧ T.2.2≤capGridCloneQueryEnvelope V m := by
  intro m T
  let n := capGridSize V m
  let S := capGridBaseListEnvelope n
  let U := S+Fintype.card V*(Fintype.card E+1)
  let B := capGridRunMixedBaseCharged ed D hD x hx
  obtain ⟨hb,hq⟩ := cap_grid_run_mixed_base_charged_bound ed D hD x hx cap hcap
  obtain ⟨L,W,hRun,_,_,_,_,_,_,_,hLen,_⟩ :=
    cap_grid_run_mixed_base_correct ed D hD x hx cap hcap
  have hR : B.1=some L := (cap_grid_run_mixed_base_charged_result ed D hD x hx).trans hRun
  have hLen' : L.length≤S := by simpa only [capGridBaseListEnvelope,pow_two,S,n,m] using hLen
  let R := commonDen (L.map Prod.fst)
  let M := L.map (fun a=>(capGridRationalNumerator (D*R) a.1,a.2))
  let C := capGridSingletonSweepCharged ed cap (capGridSingletonLabels ed) (fun e=>x e*R)
    (capGridVertexOrder V) M
  have hv : (capGridVertexOrder V).length=Fintype.card V := by simp [capGridVertexOrder]
  have hml : M.length≤S := by simpa [M] using hLen'
  have hSlots (v : V) : (capGridSingletonLabels ed v).length≤Fintype.card E := by
    simp only [capGridSingletonLabels,Finset.length_sort]
    exact Finset.card_le_univ _
  have hC : C.2≤Fintype.card V*(U*(Fintype.card E*(2*Fintype.card E+6))) := by
    have H := cap_grid_singleton_sweep_charged_bound ed cap (capGridSingletonLabels ed)
      (fun e=>x e*R) (capGridVertexOrder V) M (Fintype.card E) U hSlots
      (by rw [hv]; exact Nat.add_le_add_right hml _)
    rwa [hv] at H
  unfold T capGridRunIntegerCharged
  change ((match B.1 with | none=> _ | some _=> _) :
      Option (List (ℕ×Finset E))×(ℕ×ℕ)).2.1≤_ ∧
    ((match B.1 with | none=> _ | some _=> _) :
      Option (List (ℕ×Finset E))×(ℕ×ℕ)).2.2≤_
  rw [hR]
  exact ⟨Nat.add_le_add (Nat.add_le_add hb hC) (by gcongr),hq⟩

#print axioms cap_grid_run_integer_charged_result
#print axioms cap_grid_run_integer_charged_bound
end FKS
