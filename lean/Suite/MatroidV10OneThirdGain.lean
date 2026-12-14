import Suite.MatroidV10OneThirdPairFeasible
import Suite.MatroidTightExceptionBudget

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

/-- A pair of retained clients with distinct projected labels cannot each
    offer net gain above half their common pivot: deduct that pivot once
    and pay the two auxiliary removal sets, even if those sets overlap. -/
theorem one_third_retained_gain_excludes_pair_replacement
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (S : Finset E) (hS : commonRankIndependent r S)
    (q : E → ℝ) (hq : ∀ e, 0 ≤ q e)
    (f e g : E) (A B : Finset E) (hf : f ∈ S) (hA : A ⊆ S) (hB : B ⊆ S)
    (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (heGain : q f/2 < q e - rankLoad q A)
    (hgGain : q f/2 < q g - rankLoad q B)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S) :
    let D := {f} ∪ (A ∪ B)
    ¬ commonRankIndependent r (insert e (insert g (S \ D))) := by
  classical
  dsimp only
  let D : Finset E := {f} ∪ (A ∪ B)
  let T := insert e (insert g (S \ D))
  have hD : D ⊆ S := Finset.union_subset (Finset.singleton_subset_iff.mpr hf)
    (Finset.union_subset hA hB)
  have hDel : rankLoad q D ≤ q f + (rankLoad q A + rankLoad q B) := by
    have hA := rank_load_union_le q hq ({f} : Finset E) (A ∪ B)
    have hB := rank_load_union_le q hq A B
    have hh : rankLoad q ({f} : Finset E) = q f := by simp [rankLoad]
    rw [hh] at hA
    exact hA.trans (add_le_add_left hB _)
  have hStay : rankLoad q (S \ D) + rankLoad q D = rankLoad q S := Finset.sum_sdiff hD
  have heT : e ∉ insert g (S \ D) := by simp [heg,he]
  have hgT : g ∉ S \ D := fun h => hg (Finset.sdiff_subset h)
  have hT : rankLoad q T = q e + (q g + rankLoad q (S \ D)) := by
    unfold rankLoad T
    rw [Finset.sum_insert heT,Finset.sum_insert hgT]
  intro h
  have h' := hopt _ h
  change rankLoad q T ≤ rankLoad q S at h'
  linarith only [h',hT,hDel,hStay,heGain,hgGain]

#print axioms one_third_retained_gain_excludes_pair_replacement
end
end MatroidBounds
