import Suite.PPTV23GrowingSeedGram
namespace LeanSuite.PPTSlot
open scoped BigOperators Matrix
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

theorem seed_gram_zero_block_identity (d s : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (a b : B) :
    growingSeedGram d Q h s (0,a) (0,b)=(if a=b then (1:ℂ) else 0) := by
  rw [growingSeedGram_formula]
  simp only [seedColumnBottom,seedColumnTop,Fin.cases_zero,Pi.zero_apply,zero_mul,zero_add]
  rw [Finset.sum_eq_single a]
  · by_cases e : a=b <;> simp [e]
  · intro k _ hk; simp [hk]
  · simp

theorem seed_gram_anchor_marginal (d s : B→ℝ) (Q : B→B→ℝ) (h : ℝ) :
    (∑ b : B,growingSeedGram d Q h s (0,b) (0,b))=(Fintype.card B:ℂ) := by
  simp only [seed_gram_zero_block_identity,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]

theorem seed_gram_anchor_normalized_marginal [Nonempty B] (d s : B→ℝ) (Q : B→B→ℝ) (h : ℝ) :
    (∑ b : B,((Fintype.card B:ℂ)⁻¹ • growingSeedGram d Q h s) (0,b) (0,b))=1 := by
  have H : (Fintype.card B:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,seed_gram_anchor_marginal]
  exact inv_mul_cancel₀ H

#print axioms seed_gram_anchor_normalized_marginal
end
end LeanSuite.PPTSlot
