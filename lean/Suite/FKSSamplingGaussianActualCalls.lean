import Suite.FKSSamplingGaussianCachedTrace
import Suite.FKSSamplingExecutableCircuitCramer
import Suite.FKSSamplingExecutableWalk

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Full forward/backward value-size certificate for one cached null
call. B bounds tableau entries and ratios, C bounds backsolved vector
coordinates, and S bounds every partial dot sum. -/
def SamplingGaussianArithmeticBounds (cols : List E) (R : List (E→ℚ))
    (B C : ℤ) : Prop :=
  let run := samplingExecNullCachedTrace cols cols R
  let S := (2*(B*C))^(Fintype.card E+1)
  (∀ f∈run.forward,
    (∀ a∈f.rows,∀ e,samplingRationalBitsBox B (a e)) ∧
    ∀ p,f.pivot=some p→p f.col≠0 ∧ ∀ a∈f.rows,∀ e,
      samplingRationalBitsBox B (a f.col/p f.col) ∧
      samplingRationalBitsBox (B*B) ((a f.col/p f.col)*p e) ∧
      samplingRationalBitsBox (2*(B*(B*B))) (samplingRowEliminate f.col p a e)) ∧
  (∀ d,run.result=some d→
    ∀ f∈run.backward,
      (∀ e,samplingRationalBitsBox B (f.pivot e) ∧ samplingRationalBitsBox C (f.tail e) ∧
        samplingRationalBitsBox (B*C) (f.pivot e*f.tail e)) ∧
      (∀ sub : Finset E,samplingRationalBitsBox S (∑ e∈sub,f.pivot e*f.tail e)) ∧
      samplingRationalBitsBox (S*B) (-samplingQDot f.pivot f.tail/f.pivot f.col) ∧
      ∀ e,samplingRationalBitsBox (2*(C*(S*B)))
        (f.tail e+(-samplingQDot f.pivot f.tail/f.pivot f.col)*samplingQUnit f.col e))

theorem sampling_gaussian_integer_call_arithmetic_bounds (A : I→E→ℤ)
    (ids : List I) (hIds : ∀ i,i∈ids) (cols : List E)
    (hCols : ∀ e,e∈cols) (hNd : cols.Nodup) (hA : ∀ i e,|A i e|≤1) :
    SamplingGaussianArithmeticBounds cols (ids.map (fun i e=>(A i e:ℚ)))
      ((cols.length+1).factorial:ℤ)
      (((Fintype.card E).factorial:ℤ)*((max 1 (Fintype.card I):ℕ):ℤ)^(Fintype.card E)) := by
  let R := ids.map (fun i e=>(A i e:ℚ))
  unfold SamplingGaussianArithmeticBounds
  rw [sampling_exec_null_cached_trace_eq cols cols hCols]
  constructor
  · intro f hf
    have H : f∈samplingExecGaussianForwardTrace cols R := by
      rw [← sampling_exec_null_instrumented_forward]
      exact hf
    exact sampling_exec_forward_arithmetic_boxes A ids cols hA f H
  · intro d hd
    have H : samplingExecNull cols R=some d :=
      (sampling_exec_null_instrumented_result cols R).symm.trans hd
    exact sampling_exec_backward_arithmetic_boxes A ids hIds cols hNd hA d H

private theorem sampling_tight_tag_rows (rows : List I) (A : I→E→ℤ) (b : I→ℤ) (x : E→ℚ) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    let T := {i : I // samplingExecRow qA x i=qb i}
    let ids : List T := rows.filterMap (fun i =>
      if hi:samplingExecRow qA x i=qb i then some ⟨i,hi⟩ else none)
    ids.map (fun i e=>(A i.val e:ℚ))=samplingExecTight rows qA qb x := by
  intro qA qb T ids
  unfold ids samplingExecTight
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    by_cases hC : samplingExecRow qA x i=qb i
    · simp only [List.filterMap_cons,dif_pos hC,List.map_cons,List.filter_cons,decide_eq_true_eq.mpr hC,
        if_true,ih]
      rfl
    · simp only [List.filterMap_cons,dif_neg hC,List.filter_cons,decide_eq_false_iff_not.mpr hC,
        Bool.false_eq_true,if_false,ih]

/-- Instantiation on the actual active-row matrix used at every
fractional tight-face walk Gaussian call. -/
theorem sampling_tight_gaussian_arithmetic_bounds (rows : List I) (hRows : ∀ i,i∈rows)
    (A : I→E→ℤ) (b : I→ℤ) (x : E→ℚ) (cols : List E)
    (hCols : ∀ e,e∈cols) (hNd : cols.Nodup) (hA : ∀ i e,|A i e|≤1) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    let T := {i : I // samplingExecRow qA x i=qb i}
    SamplingGaussianArithmeticBounds cols (samplingExecTight rows qA qb x)
      ((cols.length+1).factorial:ℤ)
      (((Fintype.card E).factorial:ℤ)*((max 1 (Fintype.card T):ℕ):ℤ)^(Fintype.card E)) := by
  intro qA qb T
  let ids : List T := rows.filterMap (fun i =>
    if hi:samplingExecRow qA x i=qb i then some ⟨i,hi⟩ else none)
  have hIds (i : T) : i∈ids := by
    apply List.mem_filterMap.mpr
    exact ⟨i.val,hRows i.val,by rw [dif_pos i.property]⟩
  have H := sampling_gaussian_integer_call_arithmetic_bounds (fun i : T=>A i.val)
    ids hIds cols hCols hNd (fun i e=>hA i.val e)
  have HH : ids.map (fun i e=>(A i.val e:ℚ))=samplingExecTight rows qA qb x :=
    sampling_tight_tag_rows rows A b x
  rw [HH] at H
  exact H

/-- Instantiation on the exact augmented indicator matrix used by
support recompression, including the all-ones mass row. -/
theorem sampling_circuit_gaussian_arithmetic_bounds {k : ℕ} (cols : List E) (hCols : ∀ e,e∈cols)
    (M : Fin k→Finset E) :
    SamplingGaussianArithmeticBounds (List.finRange k)
      ((fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))
      ((k+1).factorial:ℤ) (samplingCircuitCoeffBound (Fintype.card E) k:ℤ) := by
  let ids : List (Option E) := none::cols.map some
  have hIds (i : Option E) : i∈ids := by
    cases i with
    | none => exact List.mem_cons_self
    | some e => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩)
  have hA (i : Option E) (j : Fin k) : |samplingCircuitRow M i j|≤1 := by
    cases i with
    | none => norm_num [samplingCircuitRow]
    | some e => by_cases he : e∈M j <;> simp [samplingCircuitRow,he]
  have H := sampling_gaussian_integer_call_arithmetic_bounds (samplingCircuitRow M)
    ids hIds (List.finRange k) List.mem_finRange (List.nodup_finRange k) hA
  have HR : ids.map (fun e j=>(samplingCircuitRow M e j:ℚ))=
      (fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0) := by
    unfold ids
    simp only [List.map_cons,List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    funext j
    by_cases hM : e∈M j <;> simp [samplingCircuitRow,Function.comp_def,hM]
  rw [HR] at H
  simpa [samplingCircuitCoeffBound,max_eq_right (show 1≤Fintype.card E+1 by omega),Nat.cast_mul,Nat.cast_pow] using H

#print axioms sampling_tight_gaussian_arithmetic_bounds
#print axioms sampling_circuit_gaussian_arithmetic_bounds
end FKS
