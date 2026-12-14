import Suite.MatroidV10SparseCopyCollapse
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- Plane line geometry forbids positive copies differing in exactly
one color when there are at least three colors. -/
theorem sparse_planes_force_single_copy
    (w : I → V → ℝ) (hw : ∀ i v,0≤w i v)
    (hSum : ∀ i,(∑ v : V,w i v)=1) (hC : 3≤Fintype.card I)
    (hLinear : ∀ a b : I → V, (∀ j,0<w j (a j)) → (∀ j,0<w j (b j)) →
      a≠b → ∀ i j, a i=b i → a j=b j → i=j) :
    (∀ i,∃! v,0<w i v) ∧ ∃! a : I → V,∀ i,0<w i (a i) := by
  classical
  apply sparse_product_copy_unique w hw hSum
  intro a b i ha hb hagree
  apply Classical.byContradiction
  intro hd
  have hAB : a≠b := fun h => hd (congrFun h i)
  let rest := (Finset.univ : Finset I).erase i
  have hRest : 2≤rest.card := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<rest.card by omega)
  have hMore : 0<(rest.erase j).card := by
    rw [Finset.card_erase_of_mem hj]
    omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hMore
  have hji := (Finset.mem_erase.mp hj).1
  have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  exact (Finset.mem_erase.mp hk).1
    ((hLinear a b ha hb hAB j k (hagree j hji) (hagree k hki)).symm)

#print axioms sparse_planes_force_single_copy
end
end MatroidBounds
