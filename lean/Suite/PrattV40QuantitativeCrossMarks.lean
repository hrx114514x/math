import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- An additional mark in the source §5 has many bad neighbors in a
prescribed earlier group. This count is valid for arbitrary fixed
earlier residues; it does not condition on their being uniform. -/
theorem cross_mark_count_fixed_earlier {α β : Type*} [Fintype β]
    (X : α → Type*) (G : Finset α) (S : ∀ p, Finset (X p × β))
    (x : ∀ p, X p) (r : ℕ) [∀ p, DecidableEq (X p)] [DecidableEq β] :
    r * ((Finset.univ : Finset β).filter
      (fun z => r ≤ (G.filter (fun p => (x p,z) ∈ S p)).card)).card ≤
      ∑ p ∈ G, (S p).card := by
  classical
  let Z := (Finset.univ : Finset β)
  let H := Z.filter (fun z => r ≤ (G.filter (fun p => (x p,z) ∈ S p)).card)
  have hrow (p : α) : (Z.filter (fun z => (x p,z) ∈ S p)).card ≤ (S p).card := by
    let g := fun z : β => (x p,z)
    have hi : Function.Injective g := fun a b h => congrArg Prod.snd h
    have hs : (Z.filter (fun z => (x p,z) ∈ S p)).image g ⊆ S p := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hz).2
    have h := Finset.card_le_card hs
    rwa [Finset.card_image_of_injOn hi.injOn] at h
  calc
    r * H.card = ∑ _ ∈ H, r := by simp [mul_comm]
    _ ≤ ∑ z ∈ H, (G.filter (fun p => (x p,z) ∈ S p)).card :=
      Finset.sum_le_sum (fun z hz => (Finset.mem_filter.mp hz).2)
    _ ≤ ∑ z ∈ Z, (G.filter (fun p => (x p,z) ∈ S p)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ z ∈ Z, ∑ p ∈ G, if (x p,z) ∈ S p then 1 else 0 := by
      simp [Finset.sum_boole]
    _ = ∑ p ∈ G, ∑ z ∈ Z, if (x p,z) ∈ S p then 1 else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      simpa [Finset.sum_boole] using hrow p

theorem cross_mark_proportion_fixed_earlier {α β : Type*} [Fintype β]
    (X : α → Type*) (G : Finset α) (S : ∀ p, Finset (X p × β))
    (x : ∀ p, X p) (r : ℕ) [∀ p, DecidableEq (X p)] [DecidableEq β]
    (hr : 0 < r) (hb : 0 < Fintype.card β) :
    ((((Finset.univ : Finset β).filter
      (fun z => r ≤ (G.filter (fun p => (x p,z) ∈ S p)).card)).card : ℕ) : ℝ) /
        Fintype.card β ≤ (∑ p ∈ G, (S p).card / (Fintype.card β : ℝ)) / r := by
  classical
  have h : (r : ℝ) * (((Finset.univ : Finset β).filter
      (fun z => r ≤ (G.filter (fun p => (x p,z) ∈ S p)).card)).card : ℕ) ≤
      ∑ p ∈ G, ((S p).card : ℝ) := by
    exact_mod_cast cross_mark_count_fixed_earlier X G S x r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hb' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hb
  rw [← Finset.sum_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ hb'.le
  exact (le_div_iff₀ hr').mpr (by simpa only [mul_comm] using h)

#print axioms cross_mark_count_fixed_earlier
#print axioms cross_mark_proportion_fixed_earlier
end
end QuantitativePratt
