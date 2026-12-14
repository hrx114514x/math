import Suite.FKSSamplingExecutableNull
import Suite.FKSSamplingBoundedIntegerKernel

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingCircuitRow {k : ℕ} (M : Fin k→Finset E) (e : Option E) (j : Fin k) : ℤ :=
  e.elim 1 (fun f=>if f∈M j then 1 else 0)

def samplingExecCircuit {k : ℕ} (cols : List E) (M : Fin k→Finset E) : Option (Fin k→ℚ) :=
  samplingExecNull (List.finRange k)
    ((fun _ : Fin k => (1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))

/-- The literal ordered null solver returns a nonzero affine circuit
direction when the list is longer than the indicator dimension plus one. -/
theorem sampling_exec_circuit_correct {k : ℕ} (cols : List E) (hCols : ∀ e,e∈cols)
    (M : Fin k→Finset E) (hk : Fintype.card E+1<k) :
    ∃ d : Fin k→ℚ, samplingExecCircuit cols M=some d ∧ d≠0 ∧
      (∃ i,0<d i) ∧ (∑ i,d i)=0 ∧
      ∀ e,(∑ i,if e∈M i then d i else 0)=0 := by
  classical
  let R : List (Fin k→ℚ) := (fun _=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0)
  have H := sampling_exec_null_correct (List.finRange k) R (List.nodup_finRange k)
  have hSize : Fintype.card (Option E)<Fintype.card (Fin k) := by simpa using hk
  have hA (e : Option E) (i : Fin k) : |samplingCircuitRow M e i|≤1 := by
    cases e with
    | none => norm_num [samplingCircuitRow]
    | some f => by_cases H : f∈M i <;> simp [samplingCircuitRow,H]
  obtain ⟨D,hD,hDK,_⟩ := sampling_bounded_integer_kernel (samplingCircuitRow M) hA hSize
  let d (i : Fin k) := (D i:ℚ)
  have hd : d≠0 := by
    intro H
    apply hD
    funext i
    have HH := congrFun H i
    change (D i:ℚ)=0 at HH
    exact_mod_cast HH
  have hDKq (e : Option E) : ∑ i,(samplingCircuitRow M e i:ℚ)*d i=0 := by
    unfold d
    exact_mod_cast hDK e
  have hKer : samplingRowKernel R d := by
    intro a ha
    rcases List.mem_cons.mp ha with HE|HE
    · subst a
      simpa only [samplingQDot,samplingCircuitRow,Option.elim_none,Int.cast_one] using hDKq none
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp HE
      simpa only [samplingQDot,samplingCircuitRow,Option.elim_some,apply_ite,Int.cast_one,Int.cast_zero]
        using hDKq (some e)
  cases HExec : samplingExecNull (List.finRange k) R with
  | none => exact False.elim (hd (H.2 HExec d (fun i hi=>False.elim (hi (List.mem_finRange i))) hKer))
  | some u =>
    obtain ⟨hu,_,hU⟩ := H.1 u HExec
    have hSum : (∑ i,u i)=0 := by
      simpa [samplingQDot] using
        hU (fun _=>1) (List.mem_cons_self : (fun _ : Fin k => (1:ℚ))∈R)
    have hPos : ∃ i,0<u i := by
      by_contra! h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      have Hlt : u i<0 := lt_of_le_of_ne (h i) hi
      have hB : (∑ j,u j)≤u i := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have HH := Finset.sum_nonpos (fun j (_ : j∈Finset.univ.erase i)=>h j)
        linarith only [HH]
      linarith only [hB,hSum,Hlt]
    refine ⟨u,HExec,hu,hPos,hSum,?_⟩
    intro e
    have H := hU (fun i=>if e∈M i then 1 else 0)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩))
    unfold samplingQDot at H
    simpa only [ite_mul,one_mul,zero_mul] using H

#print axioms sampling_exec_circuit_correct
end FKS
