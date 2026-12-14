import Suite.PPTV15NearBlocks
import Suite.PPTV15ContractionTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B Y : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B] [Fintype Y]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

/-- Actual marginal estimates in the next Choi map, once supplied the
fixed projector marginal bound of order t⁻². No new equality axiom
on the anchors, or equality between different tests, is used. -/
theorem near_marginals_of_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (b : Q→L₀→L₀→B→D→ℂ) (t : ℝ) (m : ℂ)
    (X : Matrix (D×Y) (D×Y) ℂ) (αreal : ∀ i, star (α i)=α i)
    (hN : LeanSuite.GlueV10.form (bobMarginal X) (tensorProductVec (fun _ : R => α))
      (tensorProductVec (fun _ : R => α))=1)
    (ht : 0<t) (C : ℝ)
    (hc : ∀ q, 0≤(contractLocal (∑ a : L₀, P (q,a)) X).trace.re ∧
          (contractLocal (∑ a : L₀, P (q,a)) X).trace.re≤C/t^2) :
    let Z := entryContract
      (symmetricPart (assembleC1 α S u pick) + ((t^3:ℝ):ℂ)•labelProjector P + m•realGroupedC0 b) X
    (∀ q, |(collapseTest Z q q).trace.re-1|≤C*t) ∧
      (∀ q q', q≠q' →
        (collapseTest Z q q+collapseTest Z q' q'-collapseTest Z q q'-collapseTest Z q' q).trace.re ≤ (2*C)*t) := by
  dsimp only
  have hN' : (contractLocal (pairOuter (tensorProductVec (fun _ : R => α))
      (tensorProductVec (fun _ : R => α))) X).trace=1 := by
    rw [rank1_contraction_expectation _ (tensorProductVec_real _ (fun _ i => αreal i)),hN]
  have hp (q : Q) : t^3 * (contractLocal (∑ a : L₀, P (q,a)) X).trace.re ≤ C*t := by
    have hh := mul_le_mul_of_nonneg_left (hc q).2 (pow_nonneg ht.le 3)
    calc
      _ ≤ t^3*(C/t^2) := hh
      _ = _ := by field_simp; ring
  constructor
  · intro q
    rw [near_blocks_of_completion α S u four hu pick P b _ m X q q]
    simp only [if_true,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,hN',Complex.add_re,
      Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le 3) (hc q).1)]
    exact hp q
  · intro q q' hn
    rw [near_test_contrast α S u four hu pick P b _ m X q q' hn]
    simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [hp q,hp q']

#print axioms near_marginals_of_completion
end
end LeanSuite.PPTSlot
