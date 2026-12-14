import Suite.FKSSamplingGaussianTableau

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
variable {I E : Type}

structure SamplingGaussianFrame (E : Type) where
  col : E
  rows : List (E→ℚ)
  pivot : Option (E→ℚ)

/-- A read-only trace of the exact forward tables used by the ordered
executable solver, with its literal first-nonzero pivot at each level. -/
def samplingExecGaussianForwardTrace :
    List E → List (E→ℚ) → List (SamplingGaussianFrame E)
  | [],_ => []
  | c::cs,R =>
    let p := R.find? (fun r=>decide (r c≠0))
    ⟨c,R,p⟩::match p with
      | none => []
      | some r => samplingExecGaussianForwardTrace cs (R.map (samplingRowEliminate c r))

theorem sampling_forward_trace_certified_aux (A : I→E→ℤ) (ids : List I) (cols : List E) :
    ∀ (P : Type) [DecidableEq P] [Fintype P] (T : I→E→ℚ),
      SamplingGaussianTableau A T P →
      ∀ f∈samplingExecGaussianForwardTrace cols (ids.map T),
        ∃ (Q : Type) (_ : DecidableEq Q) (_ : Fintype Q) (U : I→E→ℚ),
          Nonempty (SamplingGaussianTableau A U Q) ∧
          Fintype.card Q≤Fintype.card P+cols.length ∧
          f.rows=ids.map U ∧ f.pivot=f.rows.find? (fun t=>decide (t f.col≠0)) := by
  induction cols with
  | nil => intro P _ _ T H f hf; simp [samplingExecGaussianForwardTrace] at hf
  | cons c cols ih =>
    intro P _ _ T H f hf
    let p := (ids.map T).find? (fun r=>decide (r c≠0))
    change f∈(⟨c,ids.map T,p⟩:SamplingGaussianFrame E)::
      (match p with
        | none => []
        | some r => samplingExecGaussianForwardTrace cols ((ids.map T).map (samplingRowEliminate c r))) at hf
    rcases List.mem_cons.mp hf with hF|hF
    · subst f
      exact ⟨P,inferInstance,inferInstance,T,⟨H⟩,by simp,rfl,rfl⟩
    · cases hp : p with
      | none => simp [hp] at hF
      | some q =>
        have hP : (ids.map T).find? (fun r=>decide (r c≠0))=some q := hp
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hP)
        have hNz : T i c≠0 := of_decide_eq_true
          (List.find?_some (p:=fun r : E→ℚ=>decide (r c≠0)) hP)
        let U (j : I) := samplingRowEliminate c (T i) (T j)
        have HU : SamplingGaussianTableau A U (P⊕Unit) := H.step i c hNz
        have hM : f∈samplingExecGaussianForwardTrace cols (ids.map U) := by
          simpa only [hp,List.map_map,Function.comp_def] using hF
        obtain ⟨Q,hEq,hQt,V,HV,hB,hR,hP'⟩ := ih (P⊕Unit) U HU f hM
        refine ⟨Q,hEq,hQt,V,HV,?_,hR,hP'⟩
        have hD : Fintype.card (P⊕Unit)=Fintype.card P+1 := by simp
        have hLen : (c::cols).length=cols.length+1 := rfl
        omega

/-- Every observed recursive forward table of the actual solver is tied
to a nonzero original square minor; no alternate pivot path is used. -/
theorem sampling_forward_trace_certified (A : I→E→ℤ) (ids : List I) (cols : List E)
    (f : SamplingGaussianFrame E)
    (hf : f∈samplingExecGaussianForwardTrace cols (ids.map (fun i e=>(A i e:ℚ)))) :
    ∃ (Q : Type) (_ : DecidableEq Q) (_ : Fintype Q) (U : I→E→ℚ),
      Nonempty (SamplingGaussianTableau A U Q) ∧ Fintype.card Q≤cols.length ∧
      f.rows=ids.map U ∧ f.pivot=f.rows.find? (fun t=>decide (t f.col≠0)) := by
  simpa using sampling_forward_trace_certified_aux A ids cols Empty _ (SamplingGaussianTableau.initial A) f hf

#print axioms sampling_forward_trace_certified
end FKS
