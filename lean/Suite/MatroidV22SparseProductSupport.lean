import Suite.MatroidV10SparseTransversalCoupling
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I V : Type} [Fintype E] [Fintype I] [Fintype V]
  [DecidableEq E] [DecidableEq I] [DecidableEq V]

/-- Actual product copies from separately occurring fractional
representatives. Restricting to the positive copies keeps all marginals. -/
theorem sparse_construct_fractional_copies_iff_support
    (x : E → ℝ) (hx : ∀ e,0<x e) (mass : E → I → V → ℝ)
    (hMass : ∀ e i v,0≤mass e i v)
    (hRows : ∀ e i,(∑ v : V,mass e i v)=x e) :
    ∃ w : E × (I → V) → ℝ,
      (∀ a,0≤w a) ∧
      (∀ e,(∑ a : I → V,w (e,a))=x e) ∧
      (∀ e i v,(∑ a : I → V,if a i=v then w (e,a) else 0)=mass e i v) ∧
      (∀ a,0<w a ↔ ∀ i,0<mass a.1 i (a.2 i)) := by
  classical
  let p (e : E) (i : I) (v : V) := mass e i v/x e
  have hP (e : E) (i : I) : (∑ v : V,p e i v)=1 := by
    unfold p
    rw [← Finset.sum_div,hRows,div_self (hx e).ne']
  let w (a : E × (I → V)) := x a.1*(∏ i : I,p a.1 i (a.2 i))
  refine ⟨w,?_,?_,?_,?_⟩
  · intro a
    exact mul_nonneg (hx a.1).le (Finset.prod_nonneg (fun i _ =>
      div_nonneg (hMass _ _ _) (hx _).le))
  · intro e
    exact sparse_product_copy_mass (p e) (hP e) (x e)
  · intro e i v
    change (∑ a : I → V,if a i=v then x e*(∏ j : I,p e j (a j)) else 0)=mass e i v
    have hTerm (a : I → V) :
        (if a i=v then x e*(∏ j : I,p e j (a j)) else 0) =
        x e*(if a i=v then ∏ j : I,p e j (a j) else 0) := by split <;> simp
    simp_rw [hTerm]
    rw [← Finset.mul_sum]
    rw [sparse_product_copy_marginal _ (hP e)]
    dsimp [p]
    field_simp [(hx e).ne']
  · intro a
    constructor
    · intro ha i
      apply Classical.byContradiction
      intro hn
      have hZero : mass a.1 i (a.2 i)=0 := le_antisymm (le_of_not_gt hn) (hMass _ _ _)
      have hProd : (∏ j : I,p a.1 j (a.2 j))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p,hZero])
      simpa [w,hProd] using ha
    · intro h
      exact mul_pos (hx _) (Finset.prod_pos (fun i _ => div_pos (h i) (hx _)))

#print axioms sparse_construct_fractional_copies_iff_support
end
end MatroidBounds
