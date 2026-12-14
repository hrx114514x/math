import Suite.FKSGroupGraphSum
import Suite.FKSGroupGainComponentLinkSize

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_degree_at_most_rank (ed : E→Finset V) (s : Finset E) (f : E) (hs : Matching ed s) :
    (blockers ed s f).card≤(ed f).card := by
  classical
  let U := blockers ed s f
  have hp (e : E) (he : e∈U) : ∃ v,v∈ed f∩ed e :=
    Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp he).2
  let q (e : ↥U) : V := (hp e.1 e.2).choose
  have hq (e : ↥U) := Finset.mem_inter.mp (hp e.1 e.2).choose_spec
  have hI : Function.Injective q := by
    intro e g H
    apply Subtype.ext
    by_contra! H'
    have Hg : q g∈ed g.1 := (hq g).2
    rw [← H] at Hg
    exact Finset.disjoint_left.mp
      (hs e.1 (Finset.mem_filter.mp e.2).1 g.1 (Finset.mem_filter.mp g.2).1 H')
      (hq e).2 Hg
  have HB : (Finset.univ : Finset ↥U).image q⊆ed f := fun v hv=>by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (hq e).1
  have HC := Finset.card_le_card HB
  rw [Finset.card_image_of_injective _ hI,Finset.card_univ,Fintype.card_coe] at HC
  exact HC

/-- Actual component neighbors; equality class is implicit in the
relation, so no link is lost by restricting to the tagged component. -/
def gainActualNbr (ed : E→Finset V) (s t : Finset E)
    (i : ↥s⊕↥t) : Finset (↥s⊕↥t) :=
  Finset.univ.filter (matchingLinkAdj ed s t i)

theorem gain_actual_nbr_inside (ed : E→Finset V) (s t : Finset E)
    (C : MatchingLinkComponent ed s t) (i : ↥s⊕↥t)
    (hi : i∈actualComponentVertices ed s t C) :
    gainActualNbr ed s t i⊆actualComponentVertices ed s t C := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quot.sound (Finset.mem_filter.mp hj).2).symm.trans
    (Finset.mem_filter.mp hi).2⟩

theorem gain_actual_nbr_left_card (ed : E→Finset V) (s t : Finset E) (e : ↥s) :
    (gainActualNbr ed s t (Sum.inl e)).card=(blockers ed t e.1).card := by
  classical
  let B := blockers ed t e.1
  let z (f : ↥B) : ↥s⊕↥t := Sum.inr ⟨f.1,(Finset.mem_filter.mp f.2).1⟩
  have hz : Function.Injective z := by
    intro f g H
    exact Subtype.ext (congrArg (fun x : ↥t => x.1) (Sum.inr.inj H))
  have HE : gainActualNbr ed s t (Sum.inl e)=
      B.attach.image z := by
    ext i
    cases i with
    | inl i => simp [gainActualNbr,matchingLinkAdj]
    | inr i =>
      constructor
      · intro hi
        have hN := (Finset.mem_filter.mp hi).2
        have hB : i.1∈B := Finset.mem_filter.mpr ⟨i.2,fun H=>
          Finset.not_disjoint_iff_nonempty_inter.mpr hN H⟩
        exact Finset.mem_image.mpr ⟨⟨i.1,hB⟩,Finset.mem_attach _ _,rfl⟩
      · intro hi
        obtain ⟨f,hf,H⟩ := Finset.mem_image.mp hi
        have H' : (⟨f.1,(Finset.mem_filter.mp f.2).1⟩ : ↥t)=i := Sum.inr.inj H
        subst i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff_nonempty_inter.mp
          (Finset.mem_filter.mp f.2).2⟩
  rw [HE,Finset.card_image_of_injective _ hz,Finset.card_attach]

theorem gain_actual_nbr_right_card (ed : E→Finset V) (s t : Finset E) (e : ↥t) :
    (gainActualNbr ed s t (Sum.inr e)).card=(blockers ed s e.1).card := by
  classical
  let B := blockers ed s e.1
  let z (f : ↥B) : ↥s⊕↥t := Sum.inl ⟨f.1,(Finset.mem_filter.mp f.2).1⟩
  have hz : Function.Injective z := by
    intro f g H
    exact Subtype.ext (congrArg (fun x : ↥s => x.1) (Sum.inl.inj H))
  have HE : gainActualNbr ed s t (Sum.inr e)=
      B.attach.image z := by
    ext i
    cases i with
    | inr i => simp [gainActualNbr,matchingLinkAdj]
    | inl i =>
      constructor
      · intro hi
        have hN := (Finset.mem_filter.mp hi).2
        have hB : i.1∈B := Finset.mem_filter.mpr ⟨i.2,fun H=>
          Finset.not_disjoint_iff_nonempty_inter.mpr hN H.symm⟩
        exact Finset.mem_image.mpr ⟨⟨i.1,hB⟩,Finset.mem_attach _ _,rfl⟩
      · intro hi
        obtain ⟨f,hf,H⟩ := Finset.mem_image.mp hi
        have H' : (⟨f.1,(Finset.mem_filter.mp f.2).1⟩ : ↥s)=i := Sum.inl.inj H
        subst i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff_nonempty_inter.mp
          (fun Hd=>(Finset.mem_filter.mp f.2).2 Hd.symm)⟩
  rw [HE,Finset.card_image_of_injective _ hz,Finset.card_attach]

#print axioms gain_actual_nbr_left_card
#print axioms gain_actual_nbr_right_card
#print axioms gain_degree_at_most_rank
end
end FKS
