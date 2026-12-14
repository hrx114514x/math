import Suite.PrattV40QuantitativeWindowCount
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

theorem sliding_window_overlap_bound (F : Finset ℕ) (i len : ℕ) :
    (F.filter (fun s => i ∈ Finset.Ico s (s+len))).card ≤ len := by
  let Z := F.filter (fun s => i ∈ Finset.Ico s (s+len))
  let f := fun s => i-s
  have hf : Z.image f ⊆ Finset.range len := by
    intro k hk
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).2
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  have hi : Set.InjOn f (↑Z : Set ℕ) := by
    intro a ha b hb he
    have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).2).1
    have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).2).1
    dsimp [f] at he
    omega
  have hh := Finset.card_le_card hf
  rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hh

/-- Literal sliding-window excess ledger in the original geometric gain
induction. Windows may overlap arbitrarily; their multiplicity is their length. -/
theorem sliding_window_excess_failures (F : Finset ℕ) (h len : ℕ)
    (e : ℕ → ℝ) (B E : ℝ) (hE : 0 < E) (he : ∀ i < h, 0 ≤ e i)
    (hF : ∀ s ∈ F, s+len ≤ h) (hbudget : (∑ i ∈ Finset.range h, e i) ≤ B) :
    ((F.filter (fun s => E ≤ ∑ i ∈ Finset.Ico s (s+len), e i)).card : ℝ) ≤
      (len : ℝ)*B/E := by
  classical
  let Z := F.filter (fun s => E ≤ ∑ i ∈ Finset.Ico s (s+len), e i)
  have h := expensive_window_count (Finset.range h) Z (fun s => Finset.Ico s (s+len))
    e E len (fun i hi => he i (Finset.mem_range.mp hi)) (by
      intro s hs i hi
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (hF s (Finset.mem_filter.mp hs).1)))
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun i _ => sliding_window_overlap_bound Z i len)
  exact (le_div_iff₀ hE).mpr (h.trans (mul_le_mul_of_nonneg_left hbudget (by positivity)))

#print axioms sliding_window_overlap_bound
#print axioms sliding_window_excess_failures
end QuantitativePratt
