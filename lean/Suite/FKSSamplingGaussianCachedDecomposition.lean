import Suite.FKSSamplingGaussianCached
import Suite.FKSSamplingExecutableActualDecomposition

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {I E V : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]
  [DecidableEq V] [Fintype V]

def samplingExecWalkCached (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ→(E→ℚ)→Option (E→ℚ)
  | 0,_ => none
  | n+1,x =>
    match (samplingExecNullCached cols cols (samplingExecTight rows A b x)).1 with
    | none => some x
    | some d =>
      match samplingExecBoundary rows A b x d with
      | none => none
      | some (_,u) => samplingExecWalkCached rows cols A b n (samplingGaussianCache cols (fun e=>x e+u*d e))

theorem sampling_exec_walk_cached_eq (rows : List I) (cols : List E) (hCols : ∀ e,e∈cols)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    samplingExecWalkCached rows cols A b n x=samplingExecWalk rows cols A b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have HI := funext ih
    simp only [samplingExecWalkCached,samplingExecWalk,sampling_exec_null_cached_eq cols cols hCols,
      sampling_gaussian_cache_eq cols hCols,HI]
    rfl

def samplingExecBasicDecomposeCached (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ→(E→ℚ)→Option (List ((E→ℚ)×ℚ))
  | 0,_ => none
  | n+1,x =>
    match samplingExecWalkCached rows cols A b (cols.length+1) x with
    | none => none
    | some y =>
      if cols.all (fun e=>decide (x e=y e)) then some [(y,1)]
      else
        let d := samplingGaussianCache cols (fun e=>x e-y e)
        match samplingExecBoundary rows A b x d with
        | none => none
        | some (_,u) =>
          let z := samplingGaussianCache cols (fun e=>x e+u*d e)
          let α := u/(1+u)
          let γ := 1/(1+u)
          (samplingExecBasicDecomposeCached rows cols A b n z).map
            (fun L=>(y,α)::L.map (fun v=>(v.1,γ*v.2)))

theorem sampling_exec_basic_decompose_cached_eq (rows : List I) (cols : List E)
    (hCols : ∀ e,e∈cols) (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    samplingExecBasicDecomposeCached rows cols A b n x=samplingExecBasicDecompose rows cols A b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have HI := funext ih
    simp only [samplingExecBasicDecomposeCached,samplingExecBasicDecompose,
      sampling_exec_walk_cached_eq rows cols hCols,sampling_gaussian_cache_eq cols hCols,HI]
    rfl

def samplingExecFractionalDecomposeCached (ed : E→Finset V) (cols : List E) (verts : List V)
    (x : E→ℚ) : Option (List ((E→ℚ)×ℚ)) :=
  samplingExecBasicDecomposeCached ((cols.map Sum.inl)++(verts.map Sum.inr)) cols
    (samplingExecFractionalConstraint ed) samplingExecFractionalRhs (cols.length+1) x

theorem sampling_exec_fractional_decompose_cached_eq (ed : E→Finset V) (cols : List E)
    (hCols : ∀ e,e∈cols) (verts : List V) (x : E→ℚ) :
    samplingExecFractionalDecomposeCached ed cols verts x=samplingExecFractionalDecompose ed cols verts x :=
  sampling_exec_basic_decompose_cached_eq _ cols hCols _ _ _ x

#print axioms sampling_exec_fractional_decompose_cached_eq
end FKS
