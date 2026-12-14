import Suite.PPTV24QuantCrossGram
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {I J D T S : Type}
 [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D] [Fintype T] [Fintype S]
local notation "V" => D→ℂ
local notation "Q" => (I×J)×D
local notation "M" => Matrix Q Q ℂ

def quantDiagonalL (v : I→V) (w : J→V) : M :=
  ∑ i,∑ j,symmetricOuter (quantSlotEmbed i j (v i)) (quantSlotEmbed i j (w j))

theorem quant_re_symmetric_form {E : Type} [Fintype E] (x y z : E→ℂ) :
    (form (symmetricOuter x y) z z).re=(slotEvaluation z x*star (slotEvaluation z y)).re := by
  rw [symmetricOuter_form]
  change ((1/2:ℂ)*(slotEvaluation z x*star (slotEvaluation z y)+
    slotEvaluation z y*star (slotEvaluation z x))).re=_
  simp [Complex.mul_re,Complex.add_re]
  ring

theorem quantDiagonalL_local_error (z : I→J→V) (v : I→V) (w : J→V) (i0 : I) (j0 : J)
    (U : T→Q→ℂ) (B : S→Q→ℂ)
    (u1 : ∀ i,quantSlotEmbed i j0 (v i)∈Set.range U)
    (u2 : ∀ i j,quantSlotEmbed i j (w j)∈Set.range U)
    (b1 : ∀ i j,quantSlotEmbed i j (v i)-quantSlotEmbed i j0 (v i)∈Set.range B)
    (b2 : ∀ i j,quantSlotEmbed i j (w j)-quantSlotEmbed i0 j (w j)∈Set.range B) :
    |(form (quantDiagonalL v w) (quantSlotFlatten z) (quantSlotFlatten z)).re-
      ((∑ i,slotEvaluation (z i j0) (v i))*star (∑ j,slotEvaluation (z i0 j) (w j))).re| ≤
      (Fintype.card (I×J):ℝ)*(2*quantListedCap U (quantSlotFlatten z)*quantListedCap B (quantSlotFlatten z)) := by
  let Z := quantSlotFlatten z
  let α (p : I×J) := slotEvaluation Z (quantSlotEmbed p.1 p.2 (v p.1))
  let β (p : I×J) := slotEvaluation Z (quantSlotEmbed p.1 p.2 (w p.2))
  let a (i : I) := slotEvaluation Z (quantSlotEmbed i j0 (v i))
  let b (j : J) := slotEvaluation Z (quantSlotEmbed i0 j (w j))
  let MU := quantListedCap U Z
  let MB := quantListedCap B Z
  have HR : (form (quantDiagonalL v w) Z Z).re = (∑ p,α p*star (β p)).re := by
    simp [quantDiagonalL,slotForm_sum,Complex.re_sum,quant_re_symmetric_form,Fintype.sum_prod_type,α,β]
  simp_rw [←quantSlotEmbed_eval]
  change |(form (quantDiagonalL v w) Z Z).re-((∑ i,a i)*star (∑ j,b j)).re|≤_
  rw [HR,←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have Hfactor : (∑ p : I×J,a p.1*star (b p.2))=(∑ i,a i)*star (∑ j,b j) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [star_sum,Finset.mul_sum]
  rw [←Hfactor,←Finset.sum_sub_distrib]
  apply slot_norm_sum_cap
  intro p
  apply quantitative_no_square_product_error _ _ _ _ MU MB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact quantListedCap_bound U Z _ (u1 p.1)
  · exact quantListedCap_bound U Z _ (u2 p.1 p.2)
  · rw [show α p-a p.1=slotEvaluation Z (quantSlotEmbed p.1 p.2 (v p.1)-quantSlotEmbed p.1 j0 (v p.1)) by
        exact (slotEvaluation_sub_vec _ _ _).symm]
    exact quantListedCap_bound B Z _ (b1 p.1 p.2)
  · rw [show β p-b p.2=slotEvaluation Z (quantSlotEmbed p.1 p.2 (w p.2)-quantSlotEmbed i0 p.2 (w p.2)) by
        exact (slotEvaluation_sub_vec _ _ _).symm]
    exact quantListedCap_bound B Z _ (b2 p.1 p.2)

#print axioms quantDiagonalL_local_error
end
end LeanSuite.PPTSlot
