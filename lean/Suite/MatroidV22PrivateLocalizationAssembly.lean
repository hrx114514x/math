import Suite.MatroidV22PrivateUnrestrictedCandidateInsertion
import Suite.MatroidV22PrivateAlignedPairInsertion
import Suite.MatroidV10PrivateSimplification

namespace MatroidBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C G : Type} [Fintype E] [Fintype C]
  [DecidableEq E] [DecidableEq C] [DecidableEq G]

theorem private_price_of_exact_representatives
    (W : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑W : Set G) A)
    (q : E→ℝ) (price : G→ℝ)
    (hPrice : ∀ g∈W,∀ e∈A g,q e=price g)
    (S : Finset E) (hS : S⊆W.biUnion A)
    (hCount : ∀ g∈W,(S∩A g).card=1) :
    rankLoad q S=∑ g∈W,price g := by
  classical
  have hEq : W.biUnion (fun g => S∩A g)=S := by
    ext e
    constructor
    · intro h
      obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp he).1
    · intro h
      obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (hS h)
      exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_inter.mpr ⟨h,he⟩⟩
  unfold rankLoad
  rw [← hEq,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.sum_congr rfl (fun e he => hPrice g hg e (Finset.mem_inter.mp he).2),
      Finset.sum_const,hCount g hg,one_nsmul]
  · intro g hg i hi hgi
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hDis hg hi hgi))

/-- A nonloop's actual parallel classes have total feasible load at most k,
even in higher-rank local summands and with arbitrary repeated meetings. -/
theorem private_localization_meeting_capacity
    (r : C→Finset E→ℕ) (hm : ∀ c,∀ ⦃S T⦄,S⊆T → r c S≤r c T)
    (hs : ∀ c S T,r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (z : E→ℝ) (hz : ∀ a,0≤z a) (hFeas : ∀ c S,rankLoad z S≤r c S)
    (e : E) (he : ∀ c,r c {e}=1) (T : Finset E)
    (hMeet : ∀ a∈T,∃ c,r c {e,a}≤1) :
    rankLoad z T≤Fintype.card C := by
  classical
  let U (c : C) := T.filter (fun a => r c {e,a}≤1)
  have hRank (c : C) (W : Finset E) (hW : W⊆U c) : r c (insert e W)≤1 := by
    induction W using Finset.induction_on with
    | empty => simpa using (he c).le
    | @insert a W ha ih =>
      have hsub : W⊆U c := fun b hb => hW (Finset.mem_insert_of_mem hb)
      have hPair := (Finset.mem_filter.mp (hW (Finset.mem_insert_self _ _))).2
      have hh := hs c (insert e W) {e,a}
      have hInt : r c {e}≤r c (insert e W∩{e,a}) :=
        hm c (Finset.singleton_subset_iff.mpr (by simp))
      rw [show insert e W∪{e,a}=insert e (insert a W) by ext b; simp; tauto] at hh
      have hi := ih hsub
      rw [he c] at hInt
      omega
  have hBound (c : C) : rankLoad z (U c)≤1 := by
    have hh := (hm c (Finset.subset_insert e (U c))).trans (hRank c (U c) Finset.Subset.rfl)
    exact (hFeas c (U c)).trans (by exact_mod_cast hh)
  have ht : T⊆(Finset.univ : Finset C).biUnion U := by
    intro a ha
    obtain ⟨c,hc⟩ := hMeet a ha
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,hc⟩⟩
  have hSum (W : Finset C) : rankLoad z (W.biUnion U)≤∑ c ∈ W,rankLoad z (U c) := by
    induction W using Finset.induction_on with
    | empty => simp [rankLoad]
    | @insert c W hc ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hc]
      have hDiff : Disjoint (U c) (W.biUnion U \ U c) := Finset.disjoint_left.mpr
        (fun a ha hd => (Finset.mem_sdiff.mp hd).2 ha)
      rw [show U c∪W.biUnion U=U c∪(W.biUnion U \ U c) by ext a; simp]
      unfold rankLoad
      rw [Finset.sum_union hDiff]
      exact add_le_add_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset) (fun a _ _ => hz a)).trans ih) _
  calc
    _ ≤ rankLoad z ((Finset.univ : Finset C).biUnion U) :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun a _ _ => hz a)
    _ ≤ ∑ c : C,rankLoad z (U c) :=
      hSum Finset.univ
    _ ≤ ∑ _c : C,(1:ℝ) := Finset.sum_le_sum (fun c _ => hBound c)
    _ = _ := by simp

#print axioms private_price_of_exact_representatives
#print axioms private_localization_meeting_capacity
end
end MatroidBounds
