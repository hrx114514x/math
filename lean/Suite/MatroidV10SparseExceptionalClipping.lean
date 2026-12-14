import Suite.MatroidV10SparseMergeClips
import Suite.MatroidV10ActualClosure

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- A rank-one summand never requires clipping after contracting its
    selected elements: either the residual rank is unchanged or its
    entire domain belongs to the original closure. -/
theorem sparse_ordinary_summand_no_clipping
    (r : Finset E → ℕ) (hm : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (D P A : Finset E) (hP : P⊆D) (hA : A⊆D) (hD : r D≤1)
    (hDis : Disjoint A (actualRankClosure r P∩D))
    (x : E → ℝ) (hX : rankLoad x A≤r A) :
    rankLoad x A≤finiteContractRank r P A := by
  classical
  by_cases h0 : r P=0
  · rw [finiteContractRank,h0,Nat.sub_zero]
    exact hX.trans (by exact_mod_cast hm (show A⊆A∪P from Finset.subset_union_left))
  · have hP1 : r P=1 := by have h := (hm hP).trans hD; omega
    have hAll : D⊆actualRankClosure r P := by
      intro e he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hSub : insert e P⊆D := Finset.insert_subset he hP
      have hh := (hm hSub).trans hD
      have hh' : r P≤r (insert e P) := hm (Finset.subset_insert _ _)
      omega
    have hEmpty : A=∅ := by
      ext e
      simp only [Finset.not_mem_empty,iff_false]
      intro he
      exact Finset.disjoint_left.mp hDis he (Finset.mem_inter.mpr ⟨hAll (hA he),hA he⟩)
    rw [hEmpty]
    simp [rankLoad]

/-- Actual exact_sparse (1) on arbitrary summand domains. Only exceptional
    summands are charged; ordinary rank-one summands and blocked
    coordinates contribute no local clipping. -/
theorem sparse_exceptional_summands_clipping
    (Iset : Finset I) (dom pick : I → Finset E) (r : I → Finset E → ℕ)
    (hPick : ∀ i,pick i⊆dom i)
    (hm : ∀ i, ∀ ⦃A B⦄, A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (x : E → ℝ) (hx : ∀ e,0≤x e)
    (hX : ∀ i A, A⊆dom i → rankLoad x A≤r i A) :
    let C (i : I) := actualRankClosure (r i) (pick i)∩dom i
    ∃ z : E → ℝ,
      (∀ e,0≤z e ∧ z e≤x e) ∧
      (∀ i∈Iset,∀ A, A⊆dom i → Disjoint A (C i) →
        rankLoad z A≤finiteContractRank (r i) (pick i) A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ ≤
        ∑ i ∈ Iset.filter (fun i => 1<r i (dom i)),((r i (pick i):ℝ)-rankLoad x (C i)) := by
  classical
  dsimp only
  let C (i : I) := actualRankClosure (r i) (pick i)∩dom i
  have hRank (i : I) : r i (C i)=r i (pick i) := by
    have hp : pick i⊆C i := fun e he => Finset.mem_inter.mpr
      ⟨subset_actualRankClosure (r i) (pick i) he,hPick i he⟩
    have hi : C i⊆actualRankClosure (r i) (pick i) := Finset.inter_subset_left
    have hUp := hm i hi
    rw [actualRankClosure_rank (r i) (hm i) (hs i) (pick i)] at hUp
    exact le_antisymm hUp (hm i hp)
  have hContract (i : I) (A : Finset E) :
      finiteContractRank (r i) (C i) A=finiteContractRank (r i) (pick i) A := by
    have hp : pick i⊆C i := fun e he => Finset.mem_inter.mpr
      ⟨subset_actualRankClosure (r i) (pick i) he,hPick i he⟩
    have hGap := finite_contract_rank_antitone (r i) (hm i) (hs i) (pick i) (C i) hp A
    have hUp : r i (A∪pick i)≤r i (A∪C i) :=
      hm i (Finset.union_subset_union (Finset.Subset.refl _) hp)
    unfold finiteContractRank at hGap ⊢
    rw [hRank] at hGap ⊢
    exact le_antisymm hGap (Nat.sub_le_sub_right hUp _)
  let cut (i : I) (e : E) := if e∈dom i then x e else 0
  have hCut (i : I) (A : Finset E) : rankLoad (cut i) A=rankLoad x (A∩dom i) := by
    unfold rankLoad cut
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  have hClip (i : I) :
      ∃ z : E → ℝ, (∀ e,0≤z e ∧ z e≤x e) ∧
        (∀ A, A⊆dom i → Disjoint A (C i) → rankLoad z A≤finiteContractRank (r i) (pick i) A) ∧
        rankLoad x Finset.univ-rankLoad z Finset.univ ≤
          (if 1<r i (dom i) then (r i (pick i):ℝ)-rankLoad x (C i) else 0) := by
    by_cases hEx : 1<r i (dom i)
    · have hFeas (A : Finset E) : rankLoad (cut i) A≤r i A := by
        rw [hCut]
        exact (hX i _ Finset.inter_subset_right).trans
          (by exact_mod_cast hm i (show A∩dom i⊆A from Finset.inter_subset_left))
      obtain ⟨w,hw,hwKeep,hwRank,hwLoss⟩ := sparse_residual_contraction_clip (r i) (hm i) (hs i)
        (cut i) (fun e => by by_cases he : e∈dom i <;> simp [cut,he,hx]) hFeas (C i)
      let z (e : E) := if e∈dom i then w e else x e
      refine ⟨z,?_,?_,?_⟩
      · intro e
        by_cases he : e∈dom i
        · exact ⟨by simpa [z,he] using (hw e).1,by simpa [cut,z,he] using (hw e).2⟩
        · simp [z,he,hx]
      · intro A hA hd
        rw [← hContract]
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
    · refine ⟨x,fun e => ⟨hx e,le_rfl⟩,?_,by simp [hEx]⟩
      intro A hA hDis
      exact sparse_ordinary_summand_no_clipping (r i) (hm i) (dom i) (pick i) A (hPick i)
        hA (le_of_not_gt hEx) hDis x (hX i A hA)
  choose z hz using hClip
  obtain ⟨w,hw,hDown,_,hLoss⟩ := merge_rank_clips_exact_loss Iset x hx z (fun i _ => (hz i).1)
  refine ⟨w,hw,?_,?_⟩
  · intro i hi A hA hDis
    exact (Finset.sum_le_sum (fun e _ => hDown i hi e)).trans ((hz i).2.1 A hA hDis)
  · refine hLoss.trans ?_
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum (fun i _ => (hz i).2.2)

#print axioms sparse_ordinary_summand_no_clipping
#print axioms sparse_exceptional_summands_clipping
end
end MatroidBounds
