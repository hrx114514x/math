import Suite.MatroidV10SparseClosureSplit
open scoped BigOperators
namespace MatroidBounds
section
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Exact manuscript convention: a rank-one direct summand contributes
ordinary closure slack only if P hits it, then contributes one minus its mass. -/
theorem sparse_ordinary_hit_closure_slack
    (r : Finset E → ℕ) (D P : Finset E)
    (hm : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (h0 : r ∅=0) (hD : r D=1)
    (hLoopless : ∀ e∈D,r {e}=1)
    (x : E → ℝ) :
    (r (P∩D):ℝ) - rankLoad x (actualRankClosure r (P∩D) ∩ D) =
      if (P∩D).Nonempty then 1-rankLoad x D else 0 := by
  classical
  by_cases h : (P∩D).Nonempty
  · obtain ⟨f,hf⟩ := h
    have hfD := (Finset.mem_inter.mp hf).2
    have hLow := hm (Finset.singleton_subset_iff.mpr hf)
    rw [hLoopless f hfD] at hLow
    have hUp := hm (show P∩D⊆D from Finset.inter_subset_right)
    rw [hD] at hUp
    have hR : r (P∩D)=1 := le_antisymm hUp hLow
    have hClose : actualRankClosure r (P∩D) ∩ D = D := by
      apply Finset.inter_eq_right.mpr
      intro e he
      have hu := hm (show insert e (P∩D) ⊆ D from Finset.insert_subset he Finset.inter_subset_right)
      have hl := hm (Finset.subset_insert e (P∩D))
      rw [hD] at hu
      rw [hR] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,(le_antisymm hu hl).trans hR.symm⟩
    simp [show (P∩D).Nonempty from ⟨f,hf⟩,hR,hClose]
  · have hP : P∩D=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hClose : actualRankClosure r ∅ ∩ D = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hc,hd⟩ := Finset.mem_inter.mp he
      have heq := (Finset.mem_filter.mp hc).2
      simpa [h0,hLoopless e hd] using heq
    simp [hP,h0,hClose,rankLoad]

#print axioms sparse_ordinary_hit_closure_slack
end
end MatroidBounds
