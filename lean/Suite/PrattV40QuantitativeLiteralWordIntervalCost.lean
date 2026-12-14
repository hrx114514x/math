import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem literal_list_subword_cost_sum {α G : Type*} [AddCommMonoid G]
    (w : List α) (default : α) (g : α → G) (a l : ℕ) (h : a+l ≤ w.length) :
    (((w.drop a).take l).map g).sum = ∑ i ∈ Finset.Ico a (a+l),g (w[i]?.getD default) := by
  let u := (w.drop a).take l
  have hLen : u.length = l := by
    dsimp [u]
    rw [List.length_take,List.length_drop,min_eq_left]
    omega
  have he (i : Fin l) : u[i.val]?.getD default = w[a+i.val]?.getD default := by
    dsimp only [u]
    rw [List.getElem?_take_of_lt i.isLt,List.getElem?_drop]
  have hmap : u.map g = List.ofFn (fun i : Fin l => g (w[a+i.val]?.getD default)) := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi hj
      have hi' : i < l := by simpa [hLen] using hi
      have hh := he ⟨i,hi'⟩
      simpa [List.getElem?_eq_getElem (show i < u.length by omega)] using congrArg g hh
  change (u.map g).sum = _
  rw [hmap,List.sum_ofFn,← Finset.sum_range (fun i => g (w[a+i]?.getD default)), Finset.sum_Ico_eq_sum_range]
  simp

#print axioms literal_list_subword_cost_sum
end
end QuantitativePratt
