import Suite.FKSSamplingWalkRootsGrid
import Suite.FKSSamplingExecutableWalk
namespace FKS
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]
theorem sampling_exec_walk_endpoint_in_roots (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ)
    (n : ℕ) (x y : E→ℚ) (hy : samplingExecWalk rows cols A b n x=some y) :
    y∈samplingExecWalkRoots rows cols A b n x := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    cases H : samplingExecNull cols (samplingExecTight rows A b x) with
    | none =>
      simp only [samplingExecWalk,H,Option.some.injEq] at hy
      subst y
      simp [samplingExecWalkRoots,H]
    | some d =>
      simp only [samplingExecWalk,H] at hy
      cases K : samplingExecBoundary rows A b x d with
      | none => rw [K] at hy; contradiction
      | some a =>
        rcases a with ⟨j,u⟩
        rw [K] at hy
        have HM := ih (fun e=>x e+u*d e) hy
        exact List.mem_cons_of_mem _ (show y∈(match samplingExecNull cols (samplingExecTight rows A b x) with
          | none => []
          | some d =>
            match samplingExecBoundary rows A b x d with
            | none => []
            | some (_,u) => samplingExecWalkRoots rows cols A b n (fun e=>x e+u*d e)) from by
          rw [H]
          change y∈(match samplingExecBoundary rows A b x d with
            | none => []
            | some (_,u) => samplingExecWalkRoots rows cols A b n (fun e=>x e+u*d e))
          rw [K]
          exact HM)
#print axioms sampling_exec_walk_endpoint_in_roots
end FKS
