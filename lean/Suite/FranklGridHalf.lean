import Suite.FranklJoinGrid

namespace FranklJoinGrid
open Finset
open scoped Classical
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]

/-- On any nontrivial faithful grid of chains, some element is present
on at least half of the distinct output sets. -/
theorem grid_half (n : I → ℕ) (F : Grid n → Finset T)
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) (hinj : Function.Injective F)
    (hne : ∃ i, 0 < n i) :
    ∃ t, ((Finset.univ.image F).card) ≤
      2 * ((Finset.univ.image F).filter (fun A => t ∈ A)).card := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨t,ht⟩ := single_axis_cut n F hF hinj i 0 hi
  let H := (Finset.univ : Finset (Grid n)).filter (fun x => t ∈ F x)
  let L := (Finset.univ : Finset (Grid n)).filter (fun x => t ∉ F x)
  let shift (x : Grid n) := Function.update x i ⟨1, by omega⟩
  have hc : L.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn shift
    · intro x hx
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hx'
      have hh := (ht (shift x)).mp hx'
      simpa [shift] using hh
    · intro x hx y hy hxy
      have hx' := (ht x).mp (mem_filter.mp hx).2
      have hy' := (ht y).mp (mem_filter.mp hy).2
      funext j
      by_cases hj : j = i
      · subst j
        apply Fin.ext
        omega
      · have hh := congrFun hxy j
        simpa [shift,Function.update_of_ne hj] using hh
  have hb : (Finset.univ : Finset (Grid n)).card ≤ 2*H.card := by
    have hd : H.card+L.card = (Finset.univ : Finset (Grid n)).card :=
      filter_card_add_filter_neg_card_eq_card (fun x => t ∈ F x)
    omega
  have hEq : H.image F = (Finset.univ.image F).filter (fun A => t ∈ A) := by
    ext A
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,(mem_filter.mp hx).2⟩
    · intro ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩,rfl⟩
  refine ⟨t,?_⟩
  rw [←hEq,card_image_of_injective _ hinj,card_image_of_injective _ hinj]
  exact hb

end
end FranklJoinGrid

#print axioms FranklJoinGrid.grid_half
