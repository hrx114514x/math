import Suite.FKSSamplingGaussianInstrumented

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4900000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingGaussianLookup (e : E) : List (E×ℚ)→ℚ
  | [] => 0
  | (a,q)::xs => if a=e then q else samplingGaussianLookup e xs

/-- Eager table materialization: the output closure captures the
evaluated scalar association list, not an unevaluated row expression. -/
def samplingGaussianCache (keys : List E) (r : E→ℚ) : E→ℚ :=
  let T := keys.map (fun e=>(e,r e))
  fun e=>samplingGaussianLookup e T

theorem sampling_gaussian_lookup_map (keys : List E) (r : E→ℚ) (e : E)
    (he : e∈keys) : samplingGaussianCache keys r e=r e := by
  induction keys with
  | nil => simp at he
  | cons j keys ih =>
    by_cases H : j=e
    · subst j
      simp [samplingGaussianCache,samplingGaussianLookup]
    · have hE : e∈keys := by simpa [Ne.symm H] using he
      simpa only [samplingGaussianCache,List.map_cons,samplingGaussianLookup,if_neg H] using ih hE

theorem sampling_gaussian_cache_eq (keys : List E) (hKeys : ∀ e,e∈keys) (r : E→ℚ) :
    samplingGaussianCache keys r=r :=
  funext fun e=>sampling_gaussian_lookup_map keys r e (hKeys e)

/-- A compositional upper charge for scalar arithmetic and price
comparisons of one materialized forward/backward level. Column/row
index lookup and Lean runtime instructions are not counted as scalar
rational arithmetic. A row update uses at most 3 scalar operations per
cell, and a back-substitution at most a length-|E| dot plus two per cell. -/
def samplingGaussianLevelBudget (rows cells ambient : ℕ) : ℕ :=
  rows*(3*cells+1)+2*ambient+2+2*cells

/-- Materialized exact source algorithm with explicit accumulated
arithmetic charge. A stored row value is fetched from its table at
the following level, avoiding repeated evaluation of old row formulas. -/
def samplingExecNullCached (keys : List E) :
    List E→List (E→ℚ)→Option (E→ℚ)×ℕ
  | [],_ => (none,0)
  | c::cs,R =>
    match R.find? (fun r=>decide (r c≠0)) with
    | none => (some (samplingGaussianCache keys (samplingQUnit c)),R.length)
    | some p =>
      let T := R.map (fun r=>samplingGaussianCache keys (samplingRowEliminate c p r))
      let N := samplingExecNullCached keys cs T
      let d := N.1.map (fun w=>
        let a := -samplingQDot p w/p c
        samplingGaussianCache keys (fun e=>w e+a*samplingQUnit c e))
      (d,N.2+samplingGaussianLevelBudget R.length keys.length (Fintype.card E))

/-- The materialized evaluator agrees exactly with the uninstrumented
actual solver at every input with a complete cache key list. -/
theorem sampling_exec_null_cached_eq (keys cols : List E) (hKeys : ∀ e,e∈keys)
    (R : List (E→ℚ)) :
    (samplingExecNullCached keys cols R).1=samplingExecNull cols R := by
  induction cols generalizing R with
  | nil => rfl
  | cons c cs ih =>
    cases H : R.find? (fun p=>decide (p c≠0)) with
    | none =>
      simp only [samplingExecNullCached,samplingExecNull,H,sampling_gaussian_cache_eq keys hKeys]
    | some p =>
      have hRows : (R.map (fun r=>samplingGaussianCache keys (samplingRowEliminate c p r))) =
          R.map (samplingRowEliminate c p) := by
        apply List.map_congr_left
        intro r _
        exact sampling_gaussian_cache_eq keys hKeys _
      simp only [samplingExecNullCached,samplingExecNull,H,hRows,ih,
        sampling_gaussian_cache_eq keys hKeys]

/-- Number of materialized levels times a uniform per-level budget.
This is a checked arithmetic charge for the exact algorithm, not a
bound on the wall clock of the compiled Lean evaluation. -/
theorem sampling_exec_null_cached_work (keys cols : List E) (R : List (E→ℚ)) :
    (samplingExecNullCached keys cols R).2≤
      cols.length*samplingGaussianLevelBudget R.length keys.length (Fintype.card E) := by
  induction cols generalizing R with
  | nil => simp [samplingExecNullCached]
  | cons c cs ih =>
    cases H : R.find? (fun p=>decide (p c≠0)) with
    | none =>
      simp only [samplingExecNullCached,H,List.length_cons,Nat.succ_mul]
      have hR : R.length≤samplingGaussianLevelBudget R.length keys.length (Fintype.card E) := by
        unfold samplingGaussianLevelBudget
        have H : R.length≤R.length*(3*keys.length+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    | some p =>
      have hI := ih (R.map (fun r=>samplingGaussianCache keys (samplingRowEliminate c p r)))
      simp only [List.length_map] at hI
      simp only [samplingExecNullCached,H,List.length_cons,Nat.succ_mul]
      omega

#print axioms sampling_exec_null_cached_eq
#print axioms sampling_exec_null_cached_work
end FKS
