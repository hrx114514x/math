import Suite.FKSSamplingBoundaryArithmeticWidth
import Suite.FKSSamplingActualNestedWidth
import Suite.FKSSamplingCachedRootEquivalence

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

private theorem exec_tight_int_kernel (rows : List I) (hRows : ∀ i,i∈rows)
    (A : I→E→ℤ) (b : I→ℤ) (x d : E→ℚ) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    samplingRowKernel (samplingExecTight rows qA qb x) d ↔
      ∀ i∈samplingTightRows qA qb x,samplingRowValue qA d i=0 := by
  intro qA qb
  constructor
  · intro H i hi
    apply H (qA i)
    apply List.mem_map.mpr
    exact ⟨i,List.mem_filter.mpr ⟨hRows i,by
      simpa [sampling_exec_row_eq] using (sampling_tight_row_mem _ _ _ _).mp hi⟩,rfl⟩
  · intro H r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    apply H i
    apply (sampling_tight_row_mem _ _ _ _).mpr
    simpa [sampling_exec_row_eq] using (List.mem_filter.mp hi).2


/-- Literal cached preliminary null step: all product terms, partial row
sums, slacks and eligible ratios, and each chosen coordinate update.
The certificate on d is for the actual Gaussian first-free choice. -/
theorem sampling_cached_inner_boundary_width (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hNd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (hA : ∀ i e,|A i e|≤1) (hb : ∀ i,|b i|≤1)
    (x : E→ℚ) (W : ℤ) (hW : 1≤W) (hx : ∀ e,samplingRationalBitsBox W (x e))
    (d : E→ℚ) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (samplingExecNullCached cols cols (samplingExecTight rows qA qb x)).1=some d →
    let m := Fintype.card E
    let U := (m.factorial:ℤ)*((max 1 (Fintype.card I):ℕ):ℤ)^m
    let H := max W U
    let P := (2*H)^(m+1)
    let S := (2*P)*P
    (∀ e,samplingRationalBitsBox U (d e)) ∧
    (∀ i (s : Finset E),samplingRationalBitsBox ((2*H)^(s.card+1))
      (∑ e∈s,qA i e*x e) ∧ samplingRationalBitsBox ((2*H)^(s.card+1)) (∑ e∈s,qA i e*d e)) ∧
    (∀ p∈samplingBoundaryCandidates rows qA qb x d,samplingRationalBitsBox S p.2) ∧
    ∀ j u,samplingExecBoundary rows qA qb x d=some (j,u) → ∀ e,
      samplingRationalBitsBox (S*U) (u*d e) ∧
      samplingRationalBitsBox (2*(W*(S*U))) (x e+u*d e) := by
  classical
  intro qA qb hRun m U H P S
  rw [sampling_exec_null_cached_eq cols cols hCols] at hRun
  let T := samplingTightRows qA qb x
  let K := samplingExecTight rows qA qb x
  have hEqKer (z : E→ℚ) : samplingRowKernel K z ↔
      ∀ i∈T,samplingRowValue qA z i=0 := exec_tight_int_kernel rows hRows A b x z
  let Q (i : I) (e : E) : ℤ := if i∈T then A i e else 0
  have hQ (i : I) (e : E) : |Q i e|≤1 := by unfold Q; split <;> simp [hA]
  have hKQ (z : E→ℚ) : samplingRowKernel K z ↔ ∀ i,∑ e,(Q i e:ℚ)*z e=0 := by
    rw [hEqKer z]
    constructor
    · intro HH i
      by_cases hi : i∈T
      · simpa [Q,hi,samplingRowValue,qA] using HH i hi
      · simp [Q,hi]
    · intro HH i hi
      change i∈T at hi
      simpa [Q,hi,samplingRowValue,qA] using HH i
  obtain ⟨C,a,hC,hCU,ha,hCoord⟩ := sampling_exec_bounded_null_cramer cols hNd K Q hQ hKQ d hRun
  have hd (e : E) : samplingRationalBitsBox U (d e) := by
    rw [hCoord]
    exact sampling_rat_box_of_ratio _ _ _ hC.ne' (ha e) (by rw [abs_of_pos hC]; exact hCU)
  have hAQ (i e) : samplingRationalBitsBox 1 (qA i e) := by
    simpa [samplingRationalBitsBox,qA] using hA i e
  have hbQ (i) : samplingRationalBitsBox 1 (qb i) := by
    simpa [samplingRationalBitsBox,qb] using hb i
  have hHx (e) : samplingRationalBitsBox H (x e) := sampling_rat_box_mono _ (hx e) (le_max_left _ _)
  have hHd (e) : samplingRationalBitsBox H (d e) := sampling_rat_box_mono _ (hd e) (le_max_right _ _)
  have hH : 1≤H := hW.trans (le_max_left _ _)
  have hCand := (sampling_boundary_candidates_arithmetic_width rows qA qb x d H hH hAQ hbQ hHx hHd).2
  refine ⟨hd,fun i s=>⟨sampling_boundary_partial_rows_width qA x H hH hAQ hHx i s,
    sampling_boundary_partial_rows_width qA d H hH hAQ hHd i s⟩,hCand,?_⟩
  intro j u hj e
  have hu := hCand (j,u) (sampling_ordered_min_sound _ _ hj).1
  have hM := sampling_rat_box_mul u (d e) S U hu (hd e)
  exact ⟨hM,sampling_rat_box_add _ _ _ _ (hx e) hM⟩

#print axioms sampling_cached_inner_boundary_width
end FKS
