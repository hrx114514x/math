import Suite.PrattV14FrequencyProduct

namespace Pratt
open scoped BigOperators
noncomputable section

variable {X : Type*} {V : X → Type*}

/-- Conditioning any subset of genuinely free coordinates fixes exactly
    those coordinates. No arithmetic independence is assumed; this is
    a canonical product equivalence for the residual uniform family. -/
def fixedCoordinateFiber (F : X → Prop) [DecidablePred F] (base : ∀ x, V x) :
    {v : (x : X) → V x // ∀ x, F x → v x = base x} ≃
      ((x : {x : X // ¬ F x}) → V x.val) where
  toFun v x := v.val x.val
  invFun u := ⟨fun x => if h : F x then base x else u ⟨x,h⟩,
    fun x hx => by simp [hx]⟩
  left_inv v := by
    apply Subtype.ext
    funext x
    dsimp only
    by_cases hx : F x
    · rw [dif_pos hx, v.prop x hx]
    · rw [dif_neg hx]
  right_inv u := by
    funext x
    dsimp only
    rw [dif_neg x.prop]

/-- Exact real average of a product over finite independent blocks.
    The numerator and denominator are both counted finite sums. -/
theorem uniform_block_product_average {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    [∀ i, Fintype (B i)] (f : (i : I) → B i → ℝ) :
    (∑ x : (i : I) → B i, ∏ i, f i (x i)) /
        (Fintype.card ((i : I) → B i) : ℝ) =
      ∏ i, ((∑ a, f i a) / (Fintype.card (B i) : ℝ)) := by
  rw [← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

#print axioms fixedCoordinateFiber
#print axioms uniform_block_product_average
end
end Pratt
