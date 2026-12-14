import Suite.MatroidV10SparseTransversalCoupling
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- The product-support argument in Corollary 7: if distinct copies
cannot agree in every other color, each marginal has unique support. -/
theorem sparse_product_copy_unique
    (w : I → V → ℝ) (hw : ∀ i v,0≤w i v)
    (hSum : ∀ i,(∑ v : V,w i v)=1)
    (hNoOneChange : ∀ (a b : I → V) (i : I),
      (∀ j,0<w j (a j)) → (∀ j,0<w j (b j)) →
      (∀ j,j≠i → a j=b j) → a i=b i) :
    (∀ i,∃! v,0<w i v) ∧
      ∃! a : I → V,∀ i,0<w i (a i) := by
  classical
  have hPos (i : I) : ∃ v,0<w i v := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hZero : (∑ v : V,w i v)=0 := Finset.sum_eq_zero (fun v _ =>
      le_antisymm (h v) (hw i v))
    linarith only [hZero,hSum i]
  choose a ha using hPos
  have hAll (i : I) (v : V) (hv : 0<w i v) : v=a i := by
    let b := Function.update a i v
    have hb (j : I) : 0<w j (b j) := by
      by_cases hj : j=i
      · subst j; simpa [b] using hv
      · simpa [b,Function.update_of_ne hj] using ha j
    have hEq := hNoOneChange b a i hb ha (fun j hj => Function.update_of_ne hj v a)
    simpa [b] using hEq
  exact ⟨fun i => ⟨a i,ha i,hAll i⟩,⟨a,ha,fun b hb => funext (fun i => hAll i (b i) (hb i))⟩⟩

#print axioms sparse_product_copy_unique
end
end MatroidBounds
