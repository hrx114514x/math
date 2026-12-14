import Suite.MatroidV10PrivateFourMoves
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D R V : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] [DecidableEq V]

/-- Include the manuscript's separate zero-column case in the actual
four-moving-variable derivative sparsification. -/
theorem private_derivative_four_moves
    (S : D → Finset V) (hS : ∀ d,(S d).card≤2)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set D) S)
    (owner : V → Option R) (b : D → V → ℝ)
    (hb : ∀ d v,v∈S d → b d v≠0)
    (hDim : Fintype.card R<Fintype.card D) :
    ∃ f : D → ℝ,f≠0 ∧
      (∀ r : R,(∑ d : D,f d*(∑ v ∈ (S d).filter (fun v => owner v=some r),b d v))=0) ∧
      ∀ r : R,((((Finset.univ : Finset D).filter (fun d => f d≠0)).biUnion S).filter
        (fun v => owner v=some r)).card≤4 := by
  classical
  by_cases h : ∀ d, ∃ r : R,(∑ v ∈ (S d).filter (fun v => owner v=some r),b d v)≠0
  · exact private_derivative_dependence_four_moves S hS hDis owner b hb h hDim
  · push_neg at h
    obtain ⟨d₀,hd₀⟩ := h
    let f (d : D) : ℝ := if d=d₀ then 1 else 0
    refine ⟨f,?_,?_,?_⟩
    · intro hf
      have hh := congrFun hf d₀
      simp [f] at hh
    · intro r
      apply Finset.sum_eq_zero
      intro d _
      by_cases hd : d=d₀
      · subst d; simp [hd₀]
      · simp [f,hd]
    · intro r
      have hEq : (Finset.univ : Finset D).filter (fun d => f d≠0) = {d₀} := by
        ext d
        by_cases h : d=d₀ <;> simp [f,h]
      rw [hEq]
      have hD : ({d₀} : Finset D).biUnion S = S d₀ := by ext v; simp
      rw [hD]
      exact (Finset.card_filter_le _ _).trans ((hS d₀).trans (by norm_num))

#print axioms private_derivative_four_moves
end
end MatroidBounds
