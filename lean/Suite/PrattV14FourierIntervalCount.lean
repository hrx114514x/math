import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
set_option maxHeartbeats 500000

/-- In any set of nonnegative integers at most B, each fixed residue mod d
    occurs at most 1+floor(B/d) times. The injection is the actual quotient. -/
theorem residue_class_card_bound (d B a : ℕ) (S : Finset ℕ) (hS : ∀ b∈S,b≤B) :
    (S.filter (fun b => b≡a [MOD d])).card ≤ 1+B/d := by
  let U := S.filter (fun b => b≡a [MOD d])
  let f (b : ℕ) := b/d
  have Inj : Set.InjOn f (↑U : Set ℕ) := by
    intro x hx y hy heq
    have Hx := (Finset.mem_filter.mp (show x∈U from hx)).2
    have Hy := (Finset.mem_filter.mp (show y∈U from hy)).2
    have Hxy : x%d=y%d := Hx.trans Hy.symm
    have Hd₁ := Nat.div_add_mod x d
    have Hd₂ := Nat.div_add_mod y d
    change x/d=y/d at heq
    rw [heq,Hxy] at Hd₁
    exact Hd₁.symm.trans Hd₂
  have hSub : U.image f ⊆ Finset.range (1+B/d) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hb' := hS b (Finset.mem_filter.mp hb).1
    have H := Nat.div_le_div_right (c:=d) hb'
    apply Finset.mem_range.mpr
    change b/d < 1+B/d
    omega
  have H := Finset.card_le_card hSub
  rwa [Finset.card_image_of_injOn Inj,Finset.card_range] at H

theorem residue_collision_pairs_bound (d B : ℕ) (S : Finset ℕ) (hS : ∀ b∈S,b≤B) :
    (∑ a∈S, ∑ b∈S, if b≡a [MOD d] then (1:ℕ) else 0) ≤ S.card*(1+B/d) := by
  calc
    _ ≤ ∑ _a∈S,(1+B/d) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [Finset.sum_boole] using residue_class_card_bound d B a S hS
    _ = _ := by simp

#print axioms residue_collision_pairs_bound
end Pratt
