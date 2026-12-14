import Suite.PrattV40QuantitativeDigitMomentMarks
import Suite.PrattV40QuantitativePairMarkSwap

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourcePrimePairSwapEquiv (T : Finset ℕ) :
    (orderedDistinctPrimeGrid T : Type) ≃ (orderedDistinctPrimeGrid T : Type) :=
  { toFun := fun e => ⟨e.val.swap,(ordered_distinct_prime_grid_swap_mem T e.val).mpr e.property⟩
    invFun := fun e => ⟨e.val.swap,(ordered_distinct_prime_grid_swap_mem T e.val).mpr e.property⟩
    left_inv := fun e => Subtype.ext (Prod.swap_swap e.val)
    right_inv := fun e => Subtype.ext (Prod.swap_swap e.val) }

theorem source_pair_mark_digits_swap_card {Ω : Type*} (W : Finset Ω) (p q : ℕ)
    [NeZero p] [NeZero q] (ρ : Ω → ℝ) (C D : Ω → ℕ) :
    (sourcePairMarkDigits W p q ρ C D).card = (sourcePairMarkDigits W q p ρ D C).card := by
  rw [sourcePairMarkDigits_card,sourcePairMarkDigits_card,← Finset.card_map
    (f := (Equiv.prodComm (ZMod p) (ZMod q)).toEmbedding)]
  congr 1
  ext e
  rcases e with ⟨y,x⟩
  simp only [Finset.mem_map_equiv,Equiv.prodComm_symm,Equiv.prodComm_apply,
    sourcePairMarkZMod,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [weighted_centered_cross_clock_swap W p q,mul_comm (p:ℝ)]
  rfl

#print axioms source_pair_mark_digits_swap_card
end
end QuantitativePratt
