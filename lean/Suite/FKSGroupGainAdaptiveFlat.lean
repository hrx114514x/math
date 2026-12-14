import Suite.FKSGroupGainAdaptiveSieve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

theorem RetainedStarCatalogue.gainStarLive_flat
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars})
    (keep : E→Prop) (w : E→ℝ) :
    (∑ e∈(B.star j).two.subtype (fun e => e∉B.gainStarDrop j keep),w e.1.1)=
      ∑ e,if B.isLeaf e ∧ label e=j.1 ∧ keep e then w e else 0 := by
  rw [← Finset.sum_filter,← B.gainStarLive_image j keep]
  symm
  exact Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))

theorem RetainedStarCatalogue.gain_all_live_leaves_flat
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (active : C→Prop) (w : E→ℝ) :
    (∑ j : {c : C // c∈B.stars},if active j.1 then
      ∑ e∈(B.star j).two.subtype (fun e => e∉B.gainStarDrop j keep),w e.1.1 else 0)=
      ∑ e,if (B.isLeaf e ∧ keep e) ∧ active (label e) then w e else 0 := by
  classical
  calc
    _ = ∑ j : {c : C // c∈B.stars},∑ e,
        if (B.isLeaf e ∧ keep e) ∧ label e=j.1 ∧ active j.1 then w e else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : active j.1
      · rw [if_pos h,B.gainStarLive_flat]
        apply Finset.sum_congr rfl
        intro e _
        exact if_congr (by tauto) rfl rfl
      · simp [h]
    _ = _ := by
      rw [← Finset.sum_subtype B.stars (fun _ => Iff.rfl)
        (fun c => ∑ e : E,if (B.isLeaf e ∧ keep e) ∧ label e=c ∧ active c then w e else 0)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : B.isLeaf e∧keep e
      · rw [Finset.sum_eq_single (label e)]
        · simp [h]
        · intro c _ hn
          simp [Ne.symm hn]
        · exact fun hn => (hn h.1.choose).elim
      · simp [h]

#print axioms RetainedStarCatalogue.gain_all_live_leaves_flat
end
end FKS
