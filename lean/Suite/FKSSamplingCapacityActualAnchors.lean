import Suite.FKSSamplingCapacityAnchorPairs
import Suite.FKSSamplingCapacityAugmentAll
import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def capGridEligibleSite (a b : Fin m→V) (v : V) : Finset (Fin m) :=
  Finset.univ.filter (fun e=>a e=v∨b e=v)

def capGridAnchorGroup (x : Fin m→ℕ) (a b : Fin m→V) (e : Fin m) (v : V) : V×ℕ :=
  (v,capGridEligibleBucket x (capGridEligibleSite a b v) e)

def capGridSelectAnchors (x : Fin m→ℕ) (a b : Fin m→V) : Option (Fin m→V) :=
  (capGridDeterministicPairMatching (List.finRange m)
    (fun e=>capGridAnchorGroup x a b e (a e))
    (fun e=>capGridAnchorGroup x a b e (b e))).map
      (fun q e=>(q e |>.map Prod.fst).getD (a e))

theorem cap_grid_select_anchors_correct (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (a b : Fin m→V) (hne : ∀ e,a e≠b e) (ha : ∀ e,a e∈ed e) (hb : ∀ e,b e∈ed e) :
    ∃ anchor,capGridSelectAnchors x a b=some anchor ∧
      (∀ e,anchor e∈ed e) ∧
      ∀ v (T : Finset (Fin m)),(∀ e∈T,anchor e=v)→T.Nonempty→
        ∃ head∈T,(∀ e∈T,x e≤x head) ∧
          x head+2*(∑ e∈T.erase head,x e)≤∑ f∈incidentEdges ed v,x f := by
  let L := fun e=>capGridAnchorGroup x a b e (a e)
  let R := fun e=>capGridAnchorGroup x a b e (b e)
  have hLR (e : Fin m) : L e≠R e := fun H=>hne e (congrArg Prod.fst H)
  have hDegree (r : V×ℕ) : (Finset.univ.filter (fun e=>r=L e∨r=R e)).card≤2 := by
    rcases r with ⟨v,i⟩
    have hSub : (Finset.univ.filter (fun e=>⟨v,i⟩=L e∨⟨v,i⟩=R e))⊆
      (capGridEligibleSite a b v).filter (fun e=>capGridEligibleBucket x (capGridEligibleSite a b v) e=i) := by
      intro e he
      have hE := (Finset.mem_filter.mp he).2
      rcases hE with h|h
      · have hv : v=a e := congrArg Prod.fst h
        have hI : i=capGridEligibleBucket x (capGridEligibleSite a b (a e)) e := congrArg Prod.snd h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hv.symm⟩,
            by rw [hv]; exact hI.symm⟩
      · have hv : v=b e := congrArg Prod.fst h
        have hI : i=capGridEligibleBucket x (capGridEligibleSite a b (b e)) e := congrArg Prod.snd h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hv.symm⟩,
            by rw [hv]; exact hI.symm⟩
    exact (Finset.card_le_card hSub).trans ((cap_grid_eligible_bucket_correct x _).1 i)
  obtain ⟨p,hP,hI,hOptions⟩ := cap_grid_deterministic_pair_matching_correct
    (List.finRange m) List.mem_finRange L R hLR hDegree
  let anchor := fun e=>(p e |>.map Prod.fst).getD (a e)
  have hInfo (e : Fin m) : p e=some (capGridAnchorGroup x a b e (anchor e)) ∧
      (anchor e=a e∨anchor e=b e) := by
    obtain ⟨r,hr,hO⟩ := hOptions e
    rcases hO with h|h
    · have he : anchor e=a e := by simp [anchor,hr,h,L,capGridAnchorGroup]
      exact ⟨by rw [he]; exact hr.trans (congrArg some h),Or.inl he⟩
    · have he : anchor e=b e := by simp [anchor,hr,h,R,capGridAnchorGroup]
      exact ⟨by rw [he]; exact hr.trans (congrArg some h),Or.inr he⟩
  refine ⟨anchor,by simp [capGridSelectAnchors,L,R,hP,anchor],?_,?_⟩
  · intro e
    rcases (hInfo e).2 with h|h <;> rw [h]
    · exact ha e
    · exact hb e
  · intro v T hT hN
    let S := capGridEligibleSite a b v
    let k := capGridEligibleBucket x S
    have hSub : T⊆S := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hT e he,eq_comm] using (hInfo e).2⟩
    have hInj : Set.InjOn k (T:Set (Fin m)) := by
      intro e he f hf H
      have H₁ := (hInfo e).1
      have H₂ := (hInfo f).1
      rw [hT e he] at H₁
      rw [hT f hf] at H₂
      exact hI e f (v,k e) H₁ (by rw [H]; exact H₂)
    obtain ⟨e,he,hMax,hSum⟩ := (cap_grid_eligible_bucket_correct x S).2 T hSub hN hInj
    have HS : S⊆incidentEdges ed v := by
      intro f hf
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases (Finset.mem_filter.mp hf).2 with h|h
      · exact h ▸ ha _
      · exact h ▸ hb _
    exact ⟨e,he,hMax,hSum.trans (Finset.sum_le_sum_of_subset_of_nonneg HS (fun _ _ _=>Nat.zero_le _))⟩

#print axioms cap_grid_select_anchors_correct
end FKS
