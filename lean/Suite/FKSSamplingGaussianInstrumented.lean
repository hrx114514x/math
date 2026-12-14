import Suite.FKSSamplingGaussianForwardTrace

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5600000
variable {E : Type} [DecidableEq E] [Fintype E]

structure SamplingGaussianBackFrame (E : Type) where
  col : E
  tailCols : List E
  pivot : E→ℚ
  tail : E→ℚ

structure SamplingGaussianRun (E : Type) where
  result : Option (E→ℚ)
  forward : List (SamplingGaussianFrame E)
  backward : List (SamplingGaussianBackFrame E)

/-- Instrument exactly the same row operations, pivot order, and back
substitutions as samplingExecNull. The logs are not needed to solve. -/
def samplingExecNullInstrumented : List E→List (E→ℚ)→SamplingGaussianRun E
  | [],_ => ⟨none,[],[]⟩
  | c::cs,R =>
    let p := R.find? (fun r=>decide (r c≠0))
    let head := (⟨c,R,p⟩:SamplingGaussianFrame E)
    match p with
    | none => ⟨some (samplingQUnit c),[head],[]⟩
    | some r =>
      let next := samplingExecNullInstrumented cs (R.map (samplingRowEliminate c r))
      match next.result with
      | none => ⟨none,head::next.forward,next.backward⟩
      | some d =>
        ⟨some (fun e=>d e+(-samplingQDot r d/r c)*samplingQUnit c e),
          head::next.forward,⟨c,cs,r,d⟩::next.backward⟩

theorem sampling_exec_null_instrumented_result (cols : List E) (R : List (E→ℚ)) :
    (samplingExecNullInstrumented cols R).result=samplingExecNull cols R := by
  induction cols generalizing R with
  | nil => rfl
  | cons c cs ih =>
    cases H : R.find? (fun r=>decide (r c≠0)) with
    | none => simp only [samplingExecNullInstrumented,samplingExecNull,H]
    | some p =>
      have H' := ih (R.map (samplingRowEliminate c p))
      cases J : (samplingExecNullInstrumented cs (R.map (samplingRowEliminate c p))).result <;>
        simp only [samplingExecNullInstrumented,samplingExecNull,H,J,← H'] <;> rfl

theorem sampling_exec_null_instrumented_forward (cols : List E) (R : List (E→ℚ)) :
    (samplingExecNullInstrumented cols R).forward=samplingExecGaussianForwardTrace cols R := by
  induction cols generalizing R with
  | nil => rfl
  | cons c cs ih =>
    cases H : R.find? (fun r=>decide (r c≠0)) with
    | none => simp only [samplingExecNullInstrumented,samplingExecGaussianForwardTrace,H]
    | some p =>
      have H' := ih (R.map (samplingRowEliminate c p))
      cases J : (samplingExecNullInstrumented cs (R.map (samplingRowEliminate c p))).result <;>
        simp only [samplingExecNullInstrumented,samplingExecGaussianForwardTrace,H,J,H']


/-- Every actual recursive back-substitution uses a forward pivot.
Its tail is the final solution restricted to its suffix columns,
and is zero outside them. This permits actual intermediate bit bounds
from the returned Cramer certificate, rather than choosing a new vector. -/
theorem sampling_exec_backward_trace_restriction (cols : List E) (R : List (E→ℚ))
    (hNd : cols.Nodup) (d : E→ℚ) (hd : samplingExecNull cols R=some d) :
    ∀ f∈(samplingExecNullInstrumented cols R).backward,
      f.tailCols⊆cols ∧
      (∀ e∈f.tailCols,f.tail e=d e) ∧ samplingVectorIn f.tailCols f.tail ∧
      ∃ g∈(samplingExecNullInstrumented cols R).forward,
        g.col=f.col ∧ g.pivot=some f.pivot := by
  induction cols generalizing R d with
  | nil => simp [samplingExecNull] at hd
  | cons c cs ih =>
    obtain ⟨hc,hcs⟩ := List.nodup_cons.mp hNd
    cases H : R.find? (fun r=>decide (r c≠0)) with
    | none =>
      intro f hf
      simp only [samplingExecNullInstrumented,H] at hf
      exact (List.not_mem_nil hf).elim
    | some p =>
      let S := R.map (samplingRowEliminate c p)
      let t := samplingExecNullInstrumented cs S
      have HT : t.result=samplingExecNull cs S := sampling_exec_null_instrumented_result cs S
      cases Hnext : t.result with
      | none =>
        have HN : samplingExecNull cs (R.map (samplingRowEliminate c p))=none := HT.symm.trans Hnext
        simp only [samplingExecNull,H,HN,Option.map_none,reduceCtorEq] at hd
        change none = some d at hd
        contradiction
      | some w =>
        have HN : samplingExecNull cs (R.map (samplingRowEliminate c p))=some w := HT.symm.trans Hnext
        have HNext : (samplingExecNullInstrumented cs (R.map (samplingRowEliminate c p))).result=some w :=
          Hnext
        have HE : (fun e=>w e+(-samplingQDot p w/p c)*samplingQUnit c e)=d := by
          rw [samplingExecNull,H] at hd
          change Option.map _ (samplingExecNull cs (R.map (samplingRowEliminate c p)))=some d at hd
          rw [HN] at hd
          exact Option.some.inj hd
        subst d
        have HRestr (e : E) (he : e∈cs) :
            w e=w e+(-samplingQDot p w/p c)*samplingQUnit c e := by
          have He : e≠c := fun H=>hc (H ▸ he)
          simp [samplingQUnit,He]
        intro f hf
        simp only [samplingExecNullInstrumented,H,HNext,List.mem_cons] at hf
        rcases hf with rfl|hf
        · refine ⟨fun e he=>List.mem_cons_of_mem _ he,HRestr,
            (sampling_exec_null_correct cs S hcs).1 w HN |>.2.1,?_⟩
          refine ⟨⟨c,R,some p⟩,?_,rfl,rfl⟩
          simp only [samplingExecNullInstrumented,H,HNext,List.mem_cons,true_or]
        · obtain ⟨hL,hW,hZ,g,hG,hCol,hP⟩ := ih S hcs w HN f hf
          refine ⟨fun e he=>List.mem_cons_of_mem _ (hL he),
            (fun e he=>(hW e he).trans (HRestr e (hL he))),hZ,g,?_,hCol,hP⟩
          simp only [samplingExecNullInstrumented,H,HNext,List.mem_cons]
          exact Or.inr hG

#print axioms sampling_exec_null_instrumented_result
#print axioms sampling_exec_null_instrumented_forward
#print axioms sampling_exec_backward_trace_restriction
end FKS
