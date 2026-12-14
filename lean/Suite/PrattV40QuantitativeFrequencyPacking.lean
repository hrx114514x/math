import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace QuantitativePratt

/-- Finite packing of δ-separated real frequencies into a fixed arc's
coordinate interval, via their integer δ-cells. -/
theorem separated_interval_card {I : Type*} (F : Finset I) (a : I → ℝ)
    (L U δ : ℝ) (hLU : L ≤ U) (hδ : 0 < δ)
    (hI : ∀ i ∈ F, L ≤ a i ∧ a i ≤ U)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → δ ≤ |a i-a j|) :
    (F.card : ℝ) ≤ (U-L)/δ+1 := by
  classical
  let f := fun i => ⌊(a i-L)/δ⌋₊
  have hQ (i : I) (hi : i ∈ F) : 0 ≤ (a i-L)/δ :=
    div_nonneg (sub_nonneg.mpr (hI i hi).1) hδ.le
  have hi : Set.InjOn f (↑F : Set I) := by
    intro i hi j hj he
    by_contra hn
    have h1 := Nat.floor_le (hQ i hi)
    have h2 := Nat.floor_le (hQ j hj)
    have h3 := Nat.lt_floor_add_one ((a i-L)/δ)
    have h4 := Nat.lt_floor_add_one ((a j-L)/δ)
    change ⌊(a i-L)/δ⌋₊ = ⌊(a j-L)/δ⌋₊ at he
    rw [he] at h1 h3
    have hdiff1 : (a i-L)/δ - (a j-L)/δ < 1 := by linarith
    have hdiff2 : (a j-L)/δ - (a i-L)/δ < 1 := by linarith
    rw [← sub_div, sub_sub_sub_cancel_right] at hdiff1 hdiff2
    have ha := (div_lt_iff₀ hδ).1 hdiff1
    have hb := (div_lt_iff₀ hδ).1 hdiff2
    have hh := hsep i hi j hj hn
    rw [le_abs] at hh
    rcases hh with h | h <;> linarith
  have hs : F.image f ⊆ Finset.range (⌊(U-L)/δ⌋₊+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (hI i hi).2 _) hδ.le)))
  have hC := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi, Finset.card_range] at hC
  have hC' : (F.card : ℝ) ≤ (⌊(U-L)/δ⌋₊ : ℝ)+1 := by exact_mod_cast hC
  exact hC'.trans (add_le_add_right (Nat.floor_le (div_nonneg (sub_nonneg.mpr hLU) hδ.le)) _)

#print axioms separated_interval_card
end QuantitativePratt
