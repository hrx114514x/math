import Suite.FKSSamplingExecutableNull

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

def samplingExecTight (rows : List I) (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ) :
    List (E→ℚ) := (rows.filter fun i=>decide (samplingExecRow A x i=b i)).map A

private theorem exec_tight_kernel (rows : List I) (hRows : ∀ i,i∈rows)
    (A : I→E→ℚ) (b : I→ℚ) (x d : E→ℚ) :
    samplingRowKernel (samplingExecTight rows A b x) d ↔
      ∀ i∈samplingTightRows A b x,samplingRowValue A d i=0 := by
  constructor
  · intro H i hi
    apply H (A i)
    apply List.mem_map.mpr
    exact ⟨i,List.mem_filter.mpr ⟨hRows i,by
      simpa [sampling_exec_row_eq] using (sampling_tight_row_mem _ _ _ _).mp hi⟩,rfl⟩
  · intro H r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    apply H i
    apply (sampling_tight_row_mem _ _ _ _).mpr
    simpa [sampling_exec_row_eq] using (List.mem_filter.mp hi).2

def samplingExecWalk (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ → (E→ℚ) → Option (E→ℚ)
  | 0,_ => none
  | n+1,x =>
    match samplingExecNull cols (samplingExecTight rows A b x) with
    | none => some x
    | some d =>
      match samplingExecBoundary rows A b x d with
      | none => none
      | some (_,u) => samplingExecWalk rows cols A b n (fun e=>x e+u*d e)

/-- The executable walk stays in the original tight face and reaches a
basic point with one unit of fuel per remaining affine dimension plus one. -/
theorem sampling_exec_walk_correct (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (n : ℕ) (x : E→ℚ) (hx : ∀ i,samplingRowValue A x i≤b i)
    (hf : Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)<n) :
    ∃ y, samplingExecWalk rows cols A b n x=some y ∧
      (fun e=>(y e:ℝ))∈(samplingRealPolytope A b).extremePoints ℝ ∧
      (∀ i,samplingRowValue A y i≤b i) ∧ samplingTightRows A b x⊆samplingTightRows A b y := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    let T := samplingExecTight rows A b x
    have H := sampling_exec_null_correct cols T hnd
    cases HNull : samplingExecNull cols T with
    | none =>
      have hExt := sampling_tight_rows_no_q_direction_extreme A b x hx
        (fun d hd => H.2 HNull d (fun e he=>False.elim (he (hCols e)))
          ((exec_tight_kernel rows hRows A b x d).mpr hd))
      have HNull' : samplingExecNull cols (samplingExecTight rows A b x)=none := HNull
      exact ⟨x,by rw [samplingExecWalk,HNull'],hExt,hx,Finset.Subset.rfl⟩
    | some d =>
      obtain ⟨hD,_,hKer⟩ := H.1 d HNull
      have hd := (exec_tight_kernel rows hRows A b x d).mp hKer
      obtain ⟨j,t,hExec,_,_,_,hZ,hInc,_,hRank⟩ :=
        sampling_exec_boundary_correct rows hRows A b x d hx hd
          (sampling_nonzero_direction_has_positive_slope A b hBounds x d hx hD)
      let z (e : E) := x e+t*d e
      have hF : Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b z)<n := by
        have hlt : Module.finrank ℚ (samplingTightRowSpan A b x) <
            Module.finrank ℚ (samplingTightRowSpan A b z) :=
          Submodule.finrank_lt_finrank_of_lt hRank
        have hle : Module.finrank ℚ (samplingTightRowSpan A b z)≤Fintype.card E := by
          simpa only [Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le (samplingTightRowSpan A b z)
        omega
      obtain ⟨y,hRun,hy,hY,hT⟩ := ih z hZ hF
      refine ⟨y,?_,hy,hY,hInc.trans hT⟩
      have HNull' : samplingExecNull cols (samplingExecTight rows A b x)=some d := HNull
      simp only [samplingExecWalk,HNull',hExec]
      exact hRun

#print axioms sampling_exec_walk_correct
end FKS
