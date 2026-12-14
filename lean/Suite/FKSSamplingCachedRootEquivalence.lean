import Suite.FKSSamplingDecompositionRootsGrid
import Suite.FKSSamplingWalkRootsGrid
import Suite.FKSSamplingGaussianCachedDecomposition

namespace FKS
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

def samplingExecWalkRootsCached (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ→(E→ℚ)→List (E→ℚ)
  | 0,_ => []
  | n+1,x =>
    x::(match (samplingExecNullCached cols cols (samplingExecTight rows A b x)).1 with
      | none => []
      | some d =>
        match samplingExecBoundary rows A b x d with
        | none => []
        | some (_,u) => samplingExecWalkRootsCached rows cols A b n
          (samplingGaussianCache cols (fun e=>x e+u*d e)))

theorem sampling_exec_walk_roots_cached_eq (rows : List I) (cols : List E) (hCols : ∀ e,e∈cols)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    samplingExecWalkRootsCached rows cols A b n x=samplingExecWalkRoots rows cols A b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have HI := funext ih
    simp only [samplingExecWalkRootsCached,samplingExecWalkRoots,sampling_exec_null_cached_eq cols cols hCols,
      sampling_gaussian_cache_eq cols hCols,HI]
    rfl

def samplingExecDecompositionRootsCached (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) : ℕ→(E→ℚ)→ℚ→List ((E→ℚ)×ℚ)
  | 0,_,_ => []
  | n+1,x,t =>
    (x,t)::(match samplingExecWalkCached rows cols A b (cols.length+1) x with
      | none => []
      | some y =>
        if cols.all (fun e=>decide (x e=y e)) then []
        else
          let d := samplingGaussianCache cols (fun e=>x e-y e)
          match samplingExecBoundary rows A b x d with
          | none => []
          | some (_,u) =>
            let z := samplingGaussianCache cols (fun e=>x e+u*d e)
            samplingExecDecompositionRootsCached rows cols A b n z (t*(1/(1+u))))

theorem sampling_exec_decomposition_roots_cached_eq (rows : List I) (cols : List E)
    (hCols : ∀ e,e∈cols) (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) (t : ℚ) :
    samplingExecDecompositionRootsCached rows cols A b n x t=
      samplingExecDecompositionRoots rows cols A b n x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    have HI := funext fun y=>funext (ih y)
    simp only [samplingExecDecompositionRootsCached,samplingExecDecompositionRoots,
      sampling_exec_walk_cached_eq rows cols hCols,sampling_gaussian_cache_eq cols hCols,HI]
    rfl

#print axioms sampling_exec_walk_roots_cached_eq
#print axioms sampling_exec_decomposition_roots_cached_eq
end FKS
