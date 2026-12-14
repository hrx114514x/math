import Suite.MatroidV10Clipping

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E D : Type} [DecidableEq E]

/-- The common clipping algorithm preserves all protected labels provided
    every originally overloaded slot is disjoint from them. This retains
    original pivot mass in the Part III rigidity argument. -/
theorem protected_simultaneous_clipping (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (U P : Finset E) (T : Finset D) (slot : D → Finset E)
    (hsub : ∀ d ∈ T, slot d ⊆ U)
    (hProtected : ∀ d ∈ T, 1 < rankLoad x (slot d) → Disjoint P (slot d)) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ x e) ∧
      (∀ d ∈ T, rankLoad y (slot d) ≤ 1) ∧
      (∀ e ∈ P, y e=x e) ∧
      rankLoad x U - rankLoad y U ≤ ∑ d ∈ T, max 0 (rankLoad x (slot d)-1) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ => le_rfl,by simp,fun _ _ => rfl,by simp⟩
  | @insert d T hd ih =>
    have hsubT (j : D) (hj : j∈T) := hsub j (Finset.mem_insert_of_mem hj)
    have hProtT (j : D) (hj : j∈T) := hProtected j (Finset.mem_insert_of_mem hj)
    obtain ⟨y,hy,hyx,hySlot,hyProt,hyLoss⟩ := ih hsubT hProtT
    by_cases hCur : rankLoad y (slot d) ≤ 1
    · refine ⟨y,hy,hyx,?_,hyProt,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hCur
        · exact hySlot j hj'
      · rw [Finset.sum_insert hd]
        exact hyLoss.trans (by linarith only [le_max_left (0:ℝ) (rankLoad x (slot d)-1)])
    have hXo : 1 < rankLoad x (slot d) :=
      (lt_of_not_ge hCur).trans_le (Finset.sum_le_sum (fun e _ => hyx e))
    have hDis := hProtected d (Finset.mem_insert_self _ _) hXo
    obtain ⟨z,hz,hzy,hzCap,hzLoss,houtside⟩ := clip_single_slot y hy (slot d)
    have hDU := hsub d (Finset.mem_insert_self _ _)
    have hunchanged : rankLoad z (U \ slot d) = rankLoad y (U \ slot d) :=
      Finset.sum_congr rfl (fun e he => houtside e (Finset.mem_sdiff.mp he).2)
    have hsum (w : E → ℝ) :
        rankLoad w (U \ slot d) + rankLoad w (slot d) = rankLoad w U := Finset.sum_sdiff hDU
    have hzLoss' : rankLoad y U - rankLoad z U = max 0 (rankLoad y (slot d) - 1) := by
      linarith only [hsum y,hsum z,hzLoss,hunchanged]
    have hnew : max 0 (rankLoad y (slot d) - 1) ≤ max 0 (rankLoad x (slot d) - 1) :=
      max_le_max (le_refl 0) (sub_le_sub_right (Finset.sum_le_sum (fun e _ => hyx e)) 1)
    refine ⟨z,hz,fun e => (hzy e).trans (hyx e),?_,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hzCap
      · exact (Finset.sum_le_sum (fun e _ => hzy e)).trans (hySlot j h)
    · intro e he
      exact (houtside e (fun h => Finset.disjoint_left.mp hDis he h)).trans (hyProt e he)
    · rw [Finset.sum_insert hd]
      linarith only [hyLoss,hzLoss',hnew]

#print axioms protected_simultaneous_clipping
end
end MatroidBounds
