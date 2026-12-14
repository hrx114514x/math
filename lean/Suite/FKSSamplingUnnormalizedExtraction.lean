import Suite.FKSSamplingRationalFaceDecomposition
import Suite.FKSSamplingBoundaryDenominator

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

theorem sampling_rational_row_smul (A : I→E→ℚ) (u : ℚ) (z : E→ℚ) (i : I) :
    samplingRowValue A (fun e=>u*z e) i=u*samplingRowValue A z i := by
  unfold samplingRowValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

/-- The normalized opposite boundary and the manuscript's residual
mass calculation produce exactly the same extracted amount. It is
the minimum ratio over eligible row constraints. -/
theorem sampling_unnormalized_extraction (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (t : ℚ) (ht : 0<t) (w x y : E→ℚ) (hW : ∀ e,w e=t*x e)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hy : ∀ i,samplingRowValue A y i≤b i)
    (hSub : samplingTightRows A b x⊆samplingTightRows A b y) (hNe : x≠y) :
    ∃ (μ : ℚ) (i : I) (z : E→ℚ),
      0<μ ∧ μ<t ∧ 0<b i-samplingRowValue A y i ∧
      μ=(b i*t-samplingRowValue A w i)/(b i-samplingRowValue A y i) ∧
      (∀ j,0<b j-samplingRowValue A y j →
        μ≤(b j*t-samplingRowValue A w j)/(b j-samplingRowValue A y j)) ∧
      (∀ j,samplingRowValue A z j≤b j) ∧
      samplingTightRows A b x⊂samplingTightRows A b z ∧
      ∀ e,w e-μ*y e=(t-μ)*z e := by
  obtain ⟨z,i,α,γ,hα,hγ,hαγ,hRatio,_,hElig,hZ,hT,hEq⟩ :=
    sampling_extract_extreme_opposite_boundary A b hBounds x y hx hy hSub hNe
  let μ := t*α
  have hμ : 0<μ := mul_pos ht hα
  have hμ' : μ<t := by
    change t*α<t
    exact mul_lt_of_lt_one_right ht (by linarith only [hαγ,hγ])
  have HW : w=(fun e=>t*x e) := funext hW
  have HRow (j : I) : samplingRowValue A w j=t*samplingRowValue A x j := by
    rw [HW,sampling_rational_row_smul]
  have Hsplit (e : E) : w e-μ*y e=(t-μ)*z e := by
    rw [hW,hEq]
    unfold μ
    have H : γ=1-α := by linarith only [hαγ]
    rw [H]
    ring
  refine ⟨μ,i,z,hμ,hμ',hElig,?_,?_,hZ,hT,Hsplit⟩
  · unfold μ
    rw [hRatio,HRow]
    ring
  · intro j hj
    have HE : samplingRowValue A w j-μ*samplingRowValue A y j =
        (t-μ)*samplingRowValue A z j := by
      rw [← sampling_rational_row_smul A (t-μ) z j,← (funext Hsplit)]
      unfold samplingRowValue
      simp only [mul_sub,Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    have HJ := mul_le_mul_of_nonneg_left (hZ j) (sub_nonneg.mpr hμ'.le)
    apply (le_div_iff₀ hj).mpr
    linarith only [HE,HJ]

#print axioms sampling_unnormalized_extraction
end
end FKS
