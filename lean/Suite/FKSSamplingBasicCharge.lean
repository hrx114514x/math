import Suite.FKSSamplingOracleReducedChargeClosed
import Suite.FKSSamplingPlaneScanCharge
import Suite.FKSSamplingPlaneCombinedCharge

namespace FKS
open LeanSuite.SamplingThinning
structure SamplingBasicCharge where
  ratOps : ℕ
  queries : ℕ
  frames : ℕ
  deriving Repr

def samplingExecBasicCharged (n : ℕ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→Option (List (SamplingAtom E)) × SamplingBasicCharge
  | 0,_,_,_,_,_,_,_,_ => (none,⟨0,0,0⟩)
  | F+1,V,E,_,_,_,_,ed,q =>
    let y (e : E) := rationalDiscount (ed e).card*q e
    let m := Fintype.card E
    let v := Fintype.card V
    let rat := samplingPlaneScanRatCharge ed q + 10*m + 100
    let qry := samplingPlaneScanIncidenceCharge ed q
    match samplingPickNearPlane ed q n with
    | none =>
      if H : (Finset.univ : Finset E).Nonempty then
        let R := samplingDeterministicReducedOutputCharged ed y n (samplingExplicitBitCap n)
          (samplingExplicitFuel n) ((Finset.univ : Finset E).min' H)
        (some R.law,⟨rat+R.ratOps,qry+R.conflictChecks,1⟩)
      else (some [(1,∅)],⟨rat,qry,1⟩)
    | some S =>
      let X := {e : E // e∉S}
      let ed' (e : X) := samplingContractPlaneExec ed S e.val
      let q' (e : X) := q e.val
      let R := samplingExecBasicCharged n F (Option V) X ed' q'
      let C := m*(1+(m+1)*(v+1))
      match R.1 with
      | none => (none,⟨rat+R.2.ratOps,qry+C+R.2.queries,1+R.2.frames⟩)
      | some L =>
        let T := samplingRestoreContractedCharged ed S y L
        (some T.1,⟨rat+R.2.ratOps+T.2,
          qry+C+R.2.queries+4*(L.length+m)*m*m,1+R.2.frames⟩)
theorem sampling_exec_basic_charged_result (n F : ℕ) (V E : Type)
    [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E] (ed : E→Finset V) (q : E→ℚ) :
    (samplingExecBasicCharged n F V E ed q).1=samplingExecBasic n F V E ed q := by
  induction F generalizing V E with
  | zero => rfl
  | succ F ih =>
    cases h : samplingPickNearPlane ed q n with
    | none =>
      by_cases hn : (Finset.univ : Finset E).Nonempty
      · simp only [samplingExecBasicCharged,samplingExecBasic,h,dif_pos hn,
          sampling_deterministic_reduced_output_charged_result]
      · simp only [samplingExecBasicCharged,samplingExecBasic,h,dif_neg hn]
    | some S =>
      simp only [samplingExecBasicCharged,samplingExecBasic,h]
      rw [← ih]
      split <;> rename_i heq <;> simp only [heq,Option.map_none,Option.map_some,sampling_restore_contracted_charged_result] <;> rfl
theorem sampling_exec_basic_charged_fuel (n F : ℕ) (V E : Type)
    [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E] (ed : E→Finset V) (q : E→ℚ) :
    (samplingExecBasicCharged n F V E ed q).2.frames≤F := by
  induction F generalizing V E with
  | zero => exact Nat.zero_le _
  | succ F ih =>
    cases h : samplingPickNearPlane ed q n with
    | none =>
      by_cases hn : (Finset.univ : Finset E).Nonempty
      · simp only [samplingExecBasicCharged,h,dif_pos hn]; omega
      · simp only [samplingExecBasicCharged,h,dif_neg hn]; omega
    | some S =>
      simp only [samplingExecBasicCharged,h]
      let X := {e : E // e∉S}
      have H := ih (Option V) X (fun e : X=>samplingContractPlaneExec ed S e.val)
        (fun e : X=>q e.val)
      change (samplingExecBasicCharged n F (Option V) {e : E // e∉S}
        (fun e=>samplingContractPlaneExec ed S e.val) (fun e=>q e.val)).2.frames≤F at H
      split <;> (dsimp only; omega)
#print axioms sampling_exec_basic_charged_result
#print axioms sampling_exec_basic_charged_fuel
end FKS
