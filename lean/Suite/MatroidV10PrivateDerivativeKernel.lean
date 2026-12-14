import Suite.MatroidV10PrivateMinimalDependence
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D R : Type} [Fintype D] [Fintype R]

/-- More conflict-free directions than active group equations gives an
actual nonzero derivative-kernel vector. -/
theorem private_derivative_kernel_of_card_lt
    (a : D → R → ℝ) (h : Fintype.card R<Fintype.card D) :
    ∃ f : D → ℝ,f≠0 ∧ ∀ r,(∑ d : D,f d*a d r)=0 := by
  classical
  apply Classical.byContradiction
  intro hNo
  have hInd : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro f hf d
    have hRow (r : R) : (∑ d : D,f d*a d r)=0 := by
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hf r
    have hZero : f=0 := by
      apply Classical.byContradiction
      intro hn
      exact hNo ⟨f,hn,hRow⟩
    exact congrFun hZero d
  have hC := hInd.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hC
  omega

#print axioms private_derivative_kernel_of_card_lt
end
end MatroidBounds
