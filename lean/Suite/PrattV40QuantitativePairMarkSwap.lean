import Suite.PrattV40QuantitativePrimeFrequencyGrid
import Suite.PrattV40QuantitativeMarkedEnergy

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem ordered_distinct_prime_grid_swap_mem (T : Finset ℕ) (e : ℕ×ℕ) :
    e.swap ∈ orderedDistinctPrimeGrid T ↔ e ∈ orderedDistinctPrimeGrid T := by
  rcases e with ⟨p,q⟩
  simp [orderedDistinctPrimeGrid,Finset.mem_product,ne_comm,and_left_comm,and_assoc]

theorem ordered_distinct_prime_grid_swap_sum {R : Type*} [AddCommMonoid R]
    (T : Finset ℕ) (f : ℕ×ℕ → R) :
    (∑ e ∈ orderedDistinctPrimeGrid T,f e.swap) = ∑ e ∈ orderedDistinctPrimeGrid T,f e := by
  let U := orderedDistinctPrimeGrid T
  have hU : U.image Prod.swap = U := by
    ext e
    constructor
    · rintro h
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact (ordered_distinct_prime_grid_swap_mem T d).mpr hd
    · intro h
      exact Finset.mem_image.mpr ⟨e.swap,(ordered_distinct_prime_grid_swap_mem T e).mpr h,
        Prod.swap_swap e⟩
  calc
    _ = ∑ e ∈ U.image Prod.swap,f e :=
      (Finset.sum_image (fun d _ e _ h => Prod.swap_injective h)).symm
    _ = _ := by rw [hU]

theorem weighted_centered_cross_clock_swap {Ω : Type*} (W : Finset Ω) (p q : ℕ) [NeZero p] [NeZero q]
    (ρ : Ω → ℂ) (C : Ω → ZMod p) (D : Ω → ZMod q) (x : ZMod p) (y : ZMod q) :
    weightedCenteredCross W p q ρ C D x y = weightedCenteredCross W q p ρ D C y x := by
  unfold weightedCenteredCross
  apply Finset.sum_congr rfl
  intro t ht
  ring

#print axioms ordered_distinct_prime_grid_swap_sum
#print axioms weighted_centered_cross_clock_swap
end
end QuantitativePratt
