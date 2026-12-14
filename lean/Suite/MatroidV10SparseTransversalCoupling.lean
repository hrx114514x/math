import Suite.MatroidV10SparseTransversalMass
import Suite.FKSPartitionUniform
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- A finite product coupling with exact one-coordinate marginals;
this can replace the common interval refinement in Theorem 6. -/
theorem sparse_product_copy_marginal
    (w : I → V → ℝ) (hSum : ∀ i, (∑ v : V,w i v)=1)
    (i : I) (v : V) :
    (∑ a : I → V, if a i=v then ∏ j : I,w j (a j) else 0)=w i v := by
  classical
  let q (j : I) (u : V) := if j=i ∧ u≠v then 0 else w j u
  have hEq (a : I → V) :
      (if a i=v then ∏ j : I,w j (a j) else 0) = ∏ j : I,q j (a j) := by
    by_cases h : a i=v
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j; simp [q,h]
      · simp [q,hj]
    · rw [if_neg h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q,h])
  simp only [hEq,← Fintype.prod_sum]
  have hAt : (∑ u : V,q i u)=w i v := by
    have hTerm (u : V) : q i u = if u=v then w i v else 0 := by
      by_cases h : u=v <;> simp [q,h]
    simp [hTerm,Finset.sum_ite_eq']
  have hOff (j : I) (hj : j≠i) : (∑ u : V,q j u)=1 := by
    simpa [q,hj] using hSum j
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hAt]
  have hProd : (∏ j ∈ (Finset.univ : Finset I).erase i,∑ u : V,q j u)=1 :=
    Finset.prod_eq_one (fun j hj => hOff j (Finset.mem_erase.mp hj).1)
  simp [hProd]

theorem sparse_product_copy_mass
    (w : I → V → ℝ) (hSum : ∀ i, (∑ v : V,w i v)=1) (x : ℝ) :
    (∑ a : I → V,x*(∏ j : I,w j (a j)))=x := by
  classical
  rw [← Finset.mul_sum,← Fintype.prod_sum]
  simp [hSum]

#print axioms sparse_product_copy_marginal
#print axioms sparse_product_copy_mass
end
end MatroidBounds
