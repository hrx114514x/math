import Suite.FKSSamplingGaussianCached
import Suite.FKSSamplingGaussianBackwardBits

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5300000
variable {E : Type} [DecidableEq E] [Fintype E]

/-- Trace of the materialized evaluator. The actual scalar snapshots,
not just the final indicated kernel vector, agree with the reference
instrumented evaluator when every coordinate is cached. -/
def samplingExecNullCachedTrace (keys : List E) :
    List E→List (E→ℚ)→SamplingGaussianRun E
  | [],_ => ⟨none,[],[]⟩
  | c::cs,R =>
    let p := R.find? (fun r=>decide (r c≠0))
    let head := (⟨c,R,p⟩:SamplingGaussianFrame E)
    match p with
    | none => ⟨some (samplingGaussianCache keys (samplingQUnit c)),[head],[]⟩
    | some r =>
      let next := samplingExecNullCachedTrace keys cs
        (R.map (fun s=>samplingGaussianCache keys (samplingRowEliminate c r s)))
      match next.result with
      | none => ⟨none,head::next.forward,next.backward⟩
      | some d =>
        let a := -samplingQDot r d/r c
        ⟨some (samplingGaussianCache keys (fun e=>d e+a*samplingQUnit c e)),
          head::next.forward,⟨c,cs,r,d⟩::next.backward⟩

theorem sampling_exec_null_cached_trace_eq (keys cols : List E) (hKeys : ∀ e,e∈keys)
    (R : List (E→ℚ)) :
    samplingExecNullCachedTrace keys cols R=samplingExecNullInstrumented cols R := by
  induction cols generalizing R with
  | nil => rfl
  | cons c cs ih =>
    have hI : samplingExecNullCachedTrace keys cs=samplingExecNullInstrumented cs := funext ih
    simp only [samplingExecNullCachedTrace,samplingExecNullInstrumented,sampling_gaussian_cache_eq keys hKeys,
      hI]
    rfl

theorem sampling_exec_null_cached_trace_result (keys cols : List E)
    (hKeys : ∀ e,e∈keys) (R : List (E→ℚ)) :
    (samplingExecNullCachedTrace keys cols R).result=(samplingExecNullCached keys cols R).1 := by
  rw [sampling_exec_null_cached_trace_eq keys cols hKeys,
    sampling_exec_null_instrumented_result,sampling_exec_null_cached_eq keys cols hKeys]

#print axioms sampling_exec_null_cached_trace_eq
#print axioms sampling_exec_null_cached_trace_result
end FKS
