import Suite.MatroidV22SparseMergeLower
import Suite.MatroidV10SparseClipMonotonic
import Suite.MatroidV10SparseExceptionalClipping
import Suite.MatroidV10ActualClosure

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- Actual exact_sparse (1) on arbitrary summand domains. Only exceptional
    summands are charged; ordinary rank-one summands and blocked
    coordinates contribute no local clipping. -/
theorem sparse_exceptional_summands_shrink_preserving
    (Iset : Finset I) (dom oldPick pick : I → Finset E) (r : I → Finset E → ℕ)
    (hOldPick : ∀ i,oldPick i⊆dom i) (hNew : ∀ i,pick i⊆oldPick i)
    (hPick : ∀ i,pick i⊆dom i)
    (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (x old : E → ℝ) (hx : ∀ e,0≤x e) (hOld : ∀ e,0≤old e ∧ old e≤x e)
    (hOldRank : ∀ i∈Iset,∀ A,A⊆dom i →
      Disjoint A (actualRankClosure (r i) (oldPick i)∩dom i) →
      rankLoad old A≤finiteContractRank (r i) (oldPick i) A)
    (hX : ∀ i A, A⊆dom i → rankLoad x A≤r i A) :
    let C (i : I) := actualRankClosure (r i) (pick i)∩dom i
    let C₀ (i : I) := actualRankClosure (r i) (oldPick i)∩dom i
    ∃ z : E → ℝ,
      (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ e,(∀ i∈Iset,1<r i (dom i) → e∉C₀ i) → old e≤z e) ∧
      (∀ i∈Iset,∀ A, A⊆dom i → Disjoint A (C i) →
        rankLoad z A≤finiteContractRank (r i) (pick i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ ≤
        ∑ i ∈ Iset.filter (fun i => 1<r i (dom i)),((r i (pick i):ℝ)-rankLoad x (C i)) := by
  classical
  dsimp only
  let C (i : I) := actualRankClosure (r i) (pick i)∩dom i
  let C₀ (i : I) := actualRankClosure (r i) (oldPick i)∩dom i
  have hCl (i : I) (P : Finset E) (hP : P⊆dom i) :
      r i (actualRankClosure (r i) P∩dom i)=r i P := by
    have hp : P⊆actualRankClosure (r i) P∩dom i := fun e he => Finset.mem_inter.mpr
      ⟨subset_actualRankClosure (r i) P he,hP he⟩
    have hi : actualRankClosure (r i) P∩dom i⊆actualRankClosure (r i) P := Finset.inter_subset_left
    have hUp := hm i hi
    rw [actualRankClosure_rank (r i) (hm i) (hs i) P] at hUp
    exact le_antisymm hUp (hm i hp)
  have hRank (i : I) : r i (C i)=r i (pick i) := hCl i _ (hPick i)
  have hCon (i : I) (P : Finset E) (hP : P⊆dom i) (A : Finset E) :
      finiteContractRank (r i) (actualRankClosure (r i) P∩dom i) A=finiteContractRank (r i) P A := by
    let U := actualRankClosure (r i) P∩dom i
    have hp : P⊆U := fun e he => Finset.mem_inter.mpr
      ⟨subset_actualRankClosure (r i) P he,hP he⟩
    have hGap := finite_contract_rank_antitone (r i) (hm i) (hs i) P U hp A
    have hUp : r i (A∪P)≤r i (A∪U) :=
      hm i (Finset.union_subset_union (Finset.Subset.refl _) hp)
    unfold finiteContractRank at hGap ⊢
    have hR : r i U=r i P := hCl i P hP
    rw [hR] at hGap ⊢
    exact le_antisymm hGap (Nat.sub_le_sub_right hUp _)
  have hSub (i : I) : C i⊆C₀ i := by
    intro e he
    refine Finset.mem_inter.mpr ⟨?_,(Finset.mem_inter.mp he).2⟩
    have hR := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
    have hAnt := finite_contract_rank_antitone (r i) (hm i) (hs i) (pick i) (oldPick i) (hNew i) ({e}:Finset E)
    unfold finiteContractRank at hAnt
    have hIns (P : Finset E) : ({e}:Finset E)∪P=insert e P := by ext a; simp
    rw [hIns (oldPick i),hIns (pick i),hR] at hAnt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      have hm' := hm i (Finset.subset_insert e (oldPick i))
      omega⟩
  let cut (i : I) (e : E) := if e∈dom i then x e else 0
  have hCut (i : I) (A : Finset E) : rankLoad (cut i) A=rankLoad x (A∩dom i) := by
    unfold rankLoad cut
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  let cutOld (i : I) (e : E) := if e∈dom i then old e else 0
  have hClip (i : I) (hi : i∈Iset) :
      ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
        (∀ e,(1<r i (dom i) → e∉C₀ i) → old e≤z e) ∧
        (∀ A, A⊆dom i → Disjoint A (C i) → rankLoad z A≤finiteContractRank (r i) (pick i) A) ∧
        rankLoad x Finset.univ-rankLoad z Finset.univ ≤
          (if 1<r i (dom i) then (r i (pick i):ℝ)-rankLoad x (C i) else 0) := by
    by_cases hEx : 1<r i (dom i)
    · have hFeas (A : Finset E) : rankLoad (cut i) A≤r i A := by
        rw [hCut]
        exact (hX i _ Finset.inter_subset_right).trans
          (by exact_mod_cast hm i (show A∩dom i⊆A from Finset.inter_subset_left))
      have hCutFeasOld (A : Finset E) (hd : Disjoint A (C₀ i)) :
          rankLoad (cutOld i) A≤finiteContractRank (r i) (C₀ i) A := by
        have hCut' : rankLoad (cutOld i) A=rankLoad old (A∩dom i) := by
          unfold rankLoad cutOld
          rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
        rw [hCut']
        have hD : Disjoint (A∩dom i) (C₀ i) := Finset.disjoint_of_subset_left Finset.inter_subset_left hd
        have hL := hOldRank i hi (A∩dom i) Finset.inter_subset_right hD
        rw [hCon i (oldPick i) (hOldPick i)] 
        exact hL.trans (by
          have hM := hm i (Finset.union_subset_union
            (Finset.inter_subset_left : A∩dom i⊆A) (show oldPick i⊆oldPick i from Finset.Subset.rfl))
          exact_mod_cast Nat.sub_le_sub_right hM (r i (oldPick i)))
      obtain ⟨w,hw,hwKeep,_,hwRank,hwLoss⟩ := sparse_clip_after_shrinking_contraction (r i) (hm i) (hs i)
        (C₀ i) (C i) (hSub i) (cut i) (cutOld i)
        (fun e => by by_cases he : e∈dom i <;> simp [cut,he,hx])
        (fun e => by by_cases he : e∈dom i <;> simp [cutOld,cut,he,(hOld e).1,(hOld e).2])
        hFeas hCutFeasOld
      let z (e : E) := if e∈dom i then w e else x e
      refine ⟨z,?_,?_,?_,?_⟩
      · intro e
        by_cases he : e∈dom i
        · exact ⟨by simpa [z,he] using (hw e).1,by simpa [cut,z,he] using (hw e).2⟩
        · simp [z,he,hx]
      · intro e hPres
        by_cases he : e∈dom i
        · simpa [z,cutOld,he] using hwKeep e (hPres hEx)
        · simpa [z,he] using (hOld e).2
      · intro A hA hd
        rw [← hCon i (pick i) (hPick i)]
        have hh : rankLoad z A=rankLoad w A :=
          Finset.sum_congr rfl (fun e he => if_pos (hA he))
        rw [hh]
        exact hwRank A hd
      · have hLoss : rankLoad x Finset.univ-rankLoad z Finset.univ =
            rankLoad (cut i) Finset.univ-rankLoad w Finset.univ := by
          unfold rankLoad
          rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e∈dom i
          · simp [z,cut,he]
          · have hW0 : w e=0 := le_antisymm (by simpa [cut,he] using (hw e).2) (hw e).1
            simp [z,cut,he,hW0]
        rw [hLoss,if_pos hEx]
        rw [hRank,hCut i (C i),Finset.inter_eq_left.mpr Finset.inter_subset_right] at hwLoss
        exact hwLoss
    · refine ⟨x,fun e => ⟨hx e,le_rfl⟩,fun e _ => (hOld e).2,?_,by simp [hEx]⟩
      intro A hA hDis
      exact sparse_ordinary_summand_no_clipping (r i) (hm i) (dom i) (pick i) A (hPick i)
        hA (le_of_not_gt hEx) hDis x (hX i A hA)
  have hClip' (i : I) : ∃ w : E→ℝ,(∀ e,0≤w e ∧ w e≤x e) ∧
      (i∈Iset → (∀ e,(1<r i (dom i) → e∉C₀ i) → old e≤w e) ∧
        (∀ A,A⊆dom i → Disjoint A (C i) → rankLoad w A≤finiteContractRank (r i) (pick i) A) ∧
        rankLoad x Finset.univ-rankLoad w Finset.univ≤
          (if 1<r i (dom i) then (r i (pick i):ℝ)-rankLoad x (C i) else 0)) := by
    by_cases hi : i∈Iset
    · obtain ⟨w,hw,hW,hF,hL⟩ := hClip i hi
      exact ⟨w,hw,fun _ => ⟨hW,hF,hL⟩⟩
    · exact ⟨x,fun e => ⟨hx e,le_rfl⟩,fun hj => (hi hj).elim⟩
  choose z hz using hClip'
  obtain ⟨w,hw,hDown,hKeep,hLoss⟩ := sparse_merge_rank_clips_preserves_lower Iset x hx z (fun i _ => (hz i).1)
  refine ⟨w,hw,?_,?_,?_⟩
  · exact fun e he => hKeep e (old e) (hOld e).2 (fun i hi => ((hz i).2 hi).1 e (he i hi))
  · intro i hi A hA hDis
    exact (Finset.sum_le_sum (fun e _ => hDown i hi e)).trans (((hz i).2 hi).2.1 A hA hDis)
  · refine hLoss.trans ?_
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum (fun i hi => ((hz i).2 hi).2.2)

#print axioms sparse_exceptional_summands_shrink_preserving
end
end MatroidBounds
