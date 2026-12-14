import Suite.FKSSamplingExecutableBoundary
import Suite.FKSSamplingGaussianBackwardBits
namespace FKS
open scoped BigOperators
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Bounds each partial inner product in the exact boundary scan.
Shared grids can give a tighter bound, but this simple factor has
logarithm linear in the row length and the operand bit bound. -/
theorem sampling_boundary_partial_rows_width (A : I→E→ℚ) (x : E→ℚ) (W : ℤ)
    (hW : 1≤W) (hA : ∀ i e,samplingRationalBitsBox 1 (A i e))
    (hx : ∀ e,samplingRationalBitsBox W (x e)) (i : I) (s : Finset E) :
    samplingRationalBitsBox ((2*W)^(s.card+1)) (∑ e∈s,A i e*x e) := by
  apply sampling_rat_box_sum s _ W hW
  intro e _
  simpa only [one_mul] using sampling_rat_box_mul _ _ 1 W (hA i e) (hx e)

/-- Literal row slacks and all candidate selection quotients for either
of the two boundary calls. -/
theorem sampling_boundary_candidates_arithmetic_width (order : List I) (A : I→E→ℚ)
    (b : I→ℚ) (x d : E→ℚ) (W : ℤ)
    (hW : 1≤W) (hA : ∀ i e,samplingRationalBitsBox 1 (A i e))
    (hb : ∀ i,samplingRationalBitsBox 1 (b i))
    (hx : ∀ e,samplingRationalBitsBox W (x e)) (hd : ∀ e,samplingRationalBitsBox W (d e)) :
    let P := (2*W)^(Fintype.card E+1)
    (∀ i,samplingRationalBitsBox (2*P) (b i-samplingExecRow A x i)) ∧
    ∀ a∈samplingBoundaryCandidates order A b x d, samplingRationalBitsBox ((2*P)*P) a.2 := by
  intro P
  have hROW (z : E→ℚ) (hz : ∀ e,samplingRationalBitsBox W (z e)) (i : I) :
      samplingRationalBitsBox P (samplingExecRow A z i) := by
    simpa only [Finset.card_univ] using sampling_boundary_partial_rows_width A z W hW hA hz i Finset.univ
  have hS (i : I) : samplingRationalBitsBox (2*P) (b i-samplingExecRow A x i) := by
    simpa only [one_mul] using sampling_rat_box_sub _ _ 1 P (hb i) (hROW x hx i)
  refine ⟨hS,?_⟩
  rintro ⟨i,z⟩ hz
  obtain ⟨_,hPos,rfl⟩ := (sampling_boundary_candidate_mem order A b x d i z).mp hz
  rw [← sampling_exec_row_eq,← sampling_exec_row_eq]
  exact sampling_rat_box_div _ _ _ _ (ne_of_gt hPos) (hS i) (hROW d hd i)

#print axioms sampling_boundary_candidates_arithmetic_width
end FKS
