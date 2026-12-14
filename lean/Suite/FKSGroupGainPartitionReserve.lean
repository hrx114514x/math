import Suite.FKSGroupGainInternalReserve
import Suite.FKSGroupGainRobustBaseline

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainStaticPairTerm (ed : E→Finset V) (w : E→ℝ) (e f : E) : ℝ :=
  (gainStaticRankReserve (ed e).card (ed f).card*(w e*w f))/2

def gainOrderedPartReserve {C : Type} [DecidableEq C] (ed : E→Finset V)
    (label : E→C) (w : E→ℝ) (c : C) : ℝ :=
  ∑ e,∑ f,if label e=c ∧ label f=c then gainStaticPairTerm ed w e f else 0

theorem gainStaticPairTerm_diag (ed : E→Finset V) (w : E→ℝ) (e : E)
    (hne : (ed e).Nonempty) : gainStaticPairTerm ed w e e=0 := by
  have hd : discount (ed e).card≠0 :=
    (div_pos one_pos (rankFactor_pos hne.card_pos)).ne'
  have hr : rankExcess (ed e).card (ed e).card=0 := by
    unfold rankExcess
    rw [div_self hd]
    norm_num
  simp [gainStaticPairTerm,gainStaticRankReserve,hr]

/-- Same-clique and different-clique reserves assemble to the single
actual static reserve sum on the labelled meeting graph. -/
theorem gain_partition_reserve_exact (ed : E→Finset V)
    (label : E→E⊕E) (s : Finset E) (R : E→Prop) [DecidablePred R]
    (w : E→ℝ) (hne : ∀ e,(ed e).Nonempty)
    (hleft : ∀ e,R e→∃ f∈s,label e=Sum.inl f)
    (hright : ∀ e,¬R e→label e=Sum.inr e)
    (hcl : CliquePartition ed label) :
    (∑ f∈s,gainOrderedPartReserve ed label w (Sum.inl f))+
      (∑ e,∑ f,gainExternalRankReserve ed label w e f)=
      ∑ e,∑ f,if 1≤overlap ed e f then gainStaticPairTerm ed w e f else 0 := by
  classical
  have HS (e f : E) :
      (∑ g∈s,if label e=Sum.inl g ∧ label f=Sum.inl g then gainStaticPairTerm ed w e f else 0)+
        gainExternalRankReserve ed label w e f=
      if 1≤overlap ed e f then gainStaticPairTerm ed w e f else 0 := by
    by_cases h : label e=label f
    · have Hmeet : 1≤overlap ed e f := by
        unfold overlap
        exact_mod_cast (hcl e f h).card_pos
      rw [if_pos Hmeet,show gainExternalRankReserve ed label w e f=0 from if_neg (fun H => H.1 h),add_zero]
      by_cases he : R e
      · obtain ⟨g,hg,Hg⟩ := hleft e he
        rw [← h,Hg]
        simp [hg,Finset.sum_ite_eq',eq_comm]
      · have He := hright e he
        have Hf : ¬R f := by
          intro H
          obtain ⟨g,_,Hg⟩ := hleft f H
          rw [He,Hg] at h
          cases h
        have Hq := hright f Hf
        have Heq : e=f := Sum.inr.inj (He.symm.trans (h.trans Hq))
        subst f
        simp [gainStaticPairTerm_diag ed w e (hne e)]
    · have Hnot (g : E) : ¬(label e=Sum.inl g ∧ label f=Sum.inl g) :=
        fun H => h (H.1.trans H.2.symm)
      simp [Hnot,gainExternalRankReserve,gainStaticPairTerm,h]
  have Hsum : (∑ g∈s,gainOrderedPartReserve ed label w (Sum.inl g))=
      ∑ e,∑ f,∑ g∈s,if label e=Sum.inl g ∧ label f=Sum.inl g then gainStaticPairTerm ed w e f else 0 := by
    unfold gainOrderedPartReserve
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact Finset.sum_comm
  rw [Hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun f _ => HS e f)

#print axioms gain_partition_reserve_exact
end
end FKS
