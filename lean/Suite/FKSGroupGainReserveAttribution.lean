import Suite.FKSGroupGainDirtyReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainPairLeafReserve (ed : E→Finset V) (e f : E) : ℝ :=
  if (ed e).card=2 ∧ 5 ≤ (ed f).card then (99/100)*gainStaticRankReserve 2 (ed f).card else 0

theorem gain_leaf_single_left (ed : E→Finset V) (s t : Finset E) (e : ↥s) :
    gainDirtyLeafReserve ed s t (.inl e)=
      ∑ f : ↥t,if matchingLinkAdj ed s t (.inl e) (.inr f) then gainPairLeafReserve ed e.1 f.1 else 0 := by
  classical
  unfold gainDirtyLeafReserve gainActualNbr
  simp only [gainTaggedRank,Sum.elim_inl]
  by_cases H : (ed e.1).card=2
  · rw [if_pos H,Finset.filter_filter,Finset.sum_filter,Fintype.sum_sum_type]
    simp only [matchingLinkAdj,Sum.elim_inl,Sum.elim_inr,false_and,if_false,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro f _
    unfold gainPairLeafReserve
    simp only [H,true_and]
    by_cases HF : (ed e.1∩ed f.1).Nonempty <;> simp [HF]
  · rw [if_neg H]
    simp [gainPairLeafReserve,H]

theorem gain_leaf_single_right (ed : E→Finset V) (s t : Finset E) (f : ↥t) :
    gainDirtyLeafReserve ed s t (.inr f)=
      ∑ e : ↥s,if matchingLinkAdj ed s t (.inl e) (.inr f) then gainPairLeafReserve ed f.1 e.1 else 0 := by
  classical
  unfold gainDirtyLeafReserve gainActualNbr
  simp only [gainTaggedRank,Sum.elim_inr]
  by_cases H : (ed f.1).card=2
  · rw [if_pos H,Finset.filter_filter,Finset.sum_filter,Fintype.sum_sum_type]
    simp only [matchingLinkAdj,Sum.elim_inl,Sum.elim_inr,false_and,if_false,Finset.sum_const_zero,add_zero]
    apply Finset.sum_congr rfl
    intro e _
    unfold gainPairLeafReserve
    simp only [H,true_and]
    by_cases HF : (ed e.1∩ed f.1).Nonempty <;> simp [HF]
  · rw [if_neg H]
    simp [gainPairLeafReserve,H]

theorem gain_leaf_reserve_attribution_exact
    (ed : E→Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t) :
    (∑ u∈actualComponentVertices ed s t C,gainDirtyLeafReserve ed s t u)=
      ∑ k∈actualComponentLinks ed s t C,(gainPairLeafReserve ed k.1.1 k.2.1+gainPairLeafReserve ed k.2.1 k.1.1) := by
  classical
  let E₁ (e : ↥s) (f : ↥t) := matchingLinkAdj ed s t (.inl e) (.inr f)
  let C₁ (e : ↥s) := linkComponentMk ed s t (.inl e)=C
  let C₂ (f : ↥t) := linkComponentMk ed s t (.inr f)=C
  have Hc (e : ↥s) (f : ↥t) (h : E₁ e f) : C₁ e ↔ C₂ f := by
    unfold C₁ C₂
    have HE : linkComponentMk ed s t (Sum.inl e)=linkComponentMk ed s t (Sum.inr f) :=
      Quot.sound (show matchingLinkAdj ed s t (Sum.inl e) (Sum.inr f) from h)
    rw [HE]
  unfold actualComponentVertices actualComponentLinks taggedMatchingLinks
  rw [Finset.sum_filter,Fintype.sum_sum_type,Finset.filter_filter,Finset.sum_filter,Fintype.sum_prod_type]
  change
    ((∑ e : ↥s,if C₁ e then gainDirtyLeafReserve ed s t (.inl e) else 0)+
      (∑ f : ↥t,if C₂ f then gainDirtyLeafReserve ed s t (.inr f) else 0)) =
    ∑ e : ↥s,∑ f : ↥t,if E₁ e f ∧ C₁ e then
      (gainPairLeafReserve ed e.1 f.1+gainPairLeafReserve ed f.1 e.1) else 0
  simp_rw [gain_leaf_single_left,gain_leaf_single_right]
  have HLeft :
      (∑ e : ↥s,if C₁ e then ∑ f : ↥t,if E₁ e f then gainPairLeafReserve ed e.1 f.1 else 0 else 0)=
      ∑ e : ↥s,∑ f : ↥t,if E₁ e f ∧ C₁ e then gainPairLeafReserve ed e.1 f.1 else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases HE : C₁ e <;> simp [HE]
  have HRight :
      (∑ f : ↥t,if C₂ f then ∑ e : ↥s,if E₁ e f then gainPairLeafReserve ed f.1 e.1 else 0 else 0)=
      ∑ e : ↥s,∑ f : ↥t,if E₁ e f ∧ C₁ e then gainPairLeafReserve ed f.1 e.1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases HF : C₂ f
    · simp only [if_pos HF]
      apply Finset.sum_congr rfl
      intro e _
      by_cases HE : E₁ e f
      · simp [HE,(Hc e f HE).mpr HF]
      · simp [HE]
    · simp only [if_neg HF]
      symm
      apply Finset.sum_eq_zero
      intro e _
      by_cases HE : E₁ e f
      · have HC : ¬ C₁ e := fun HC=>HF ((Hc e f HE).mp HC)
        simp [HE,HC]
      · simp [HE]
  rw [HLeft,HRight,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  split <;> simp_all

/-- Accounting for dirty-leaf reserves cannot charge any link more
than once: the paid rank patterns are opposite and mutually exclusive. -/
theorem gain_leaf_reserve_bounded_by_component_reserve
    (ed : E→Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t)
    (hr : ∀ e,2 ≤ (ed e).card) :
    (∑ u∈actualComponentVertices ed s t C,gainDirtyLeafReserve ed s t u)  ≤ 
      ∑ k∈actualComponentLinks ed s t C,(99/100)*
        gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1.1 k.2.1 := by
  rw [gain_leaf_reserve_attribution_exact]
  apply Finset.sum_le_sum
  rintro ⟨e,f⟩ hk
  have hEF : ¬Disjoint (ed e.1) (ed f.1) :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
  have Hnon := gainStaticRankReserve_nonneg ((by decide : 1 ≤ 2).trans (hr e.1))
    ((by decide : 1 ≤ 2).trans (hr f.1))
  unfold gainPairLeafReserve gainLinkReserve
  by_cases HE : (ed e.1).card=2∧5 ≤ (ed f.1).card
  · have HN : ¬((ed f.1).card=2∧5 ≤ (ed e.1).card) := by omega
    have Hneq : e.1≠f.1 := fun H=>by rw [H] at HE; omega
    simp [HE,HN,Hneq,hEF,HE.1]
  by_cases HF : (ed f.1).card=2∧5 ≤ (ed e.1).card
  · have Hneq : e.1≠f.1 := fun H=>by rw [H] at HF; omega
    simp [HE,HF,Hneq,hEF,HF.1,gainStaticRankReserve_symm]
  · simp only [if_neg HE,if_neg HF,add_zero]
    split
    · exact mul_nonneg (by norm_num) Hnon
    · norm_num

#print axioms gain_leaf_reserve_bounded_by_component_reserve
end
end FKS
