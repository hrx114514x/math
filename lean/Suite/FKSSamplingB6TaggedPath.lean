import Suite.FKSSamplingB6FiniteShape
import Suite.FKSSamplingB6NoFourCycle

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The genuine three-by-three, five-link component has two explicit
ordered label lists and precisely the five consecutive tagged links. -/
theorem actual_B6_has_ordered_tagged_path (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (ha : Matching ed a) (hb : Matching ed b)
    (hA : (leftMatchingComponent ed a b C).card=3)
    (hB : (rightMatchingComponent ed a b C).card=3)
    (hCount : (actualComponentLinks ed a b C).card=5)
    (hRanks : ∀ j : ↥a ⊕ ↥b,linkComponentMk ed a b j=C  →  (ed (samplingTagLabel j)).card=2) :
    ∃ (l : Fin 3 ≃ ↥(leftMatchingComponent ed a b C))
      (r : Fin 3 ≃ ↥(rightMatchingComponent ed a b C)),
      ∀ i j : Fin 3,(ed (l i).val∩ed (r j).val).Nonempty↔i=j∨i.val=j.val+1 := by
  classical
  let A := leftMatchingComponent ed a b C
  let B := rightMatchingComponent ed a b C
  let L : Fin 3≃↥A := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hA)).symm
  let R : Fin 3≃↥B := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hB)).symm
  obtain ⟨hLA,hRB,_,_⟩ := matchingComponent_closures ed a b C
  let l (i : Fin 3) : ↥a := ⟨(L i).val,hLA (L i).property⟩
  let r (j : Fin 3) : ↥b := ⟨(R j).val,hRB (R j).property⟩
  have hLi : Function.Injective l := fun i j H=>L.injective (Subtype.ext (congrArg (fun q : ↥a=>q.val) H))
  have hRi : Function.Injective r := fun i j H=>R.injective (Subtype.ext (congrArg (fun q : ↥b=>q.val) H))
  have HL (i : Fin 3) : linkComponentMk ed a b (.inl (l i))=C :=
    ((mem_leftMatchingComponent ed a b C (L i).val).mp (L i).property).choose_spec
  have HR (j : Fin 3) : linkComponentMk ed a b (.inr (r j))=C :=
    ((mem_rightMatchingComponent ed a b C (R j).val).mp (R j).property).choose_spec
  let T (i j : Fin 3) := decide (matchingLinkAdj ed a b (.inl (l i)) (.inr (r j)))
  let Φ (q : Fin 3×Fin 3) := (l q.1,r q.2)
  have Hphi : Function.Injective Φ := fun x y H=>Prod.ext (hLi (congrArg Prod.fst H)) (hRi (congrArg Prod.snd H))
  have hLinkSet : (samplingB6BoolLinks T).image Φ=actualComponentLinks ed a b C := by
    ext q
    constructor
    · rintro H
      obtain ⟨⟨i,j⟩,Hmem,Heq⟩ := Finset.mem_image.mp H
      rw [← Heq]
      have hd := (Finset.mem_filter.mp Hmem).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,HL i⟩
      exact of_decide_eq_true hd
    · intro H
      obtain ⟨hLeft,hRight⟩ := actualComponentLinks_endpoints ed a b C q H
      have hLQ : q.1.val∈A :=
        (mem_leftMatchingComponent ed a b C q.1.val).mpr ⟨q.1.property,(Finset.mem_filter.mp hLeft).2⟩
      have hRQ : q.2.val∈B :=
        (mem_rightMatchingComponent ed a b C q.2.val).mpr ⟨q.2.property,(Finset.mem_filter.mp hRight).2⟩
      let i := L.symm ⟨q.1.val,hLQ⟩
      let j := R.symm ⟨q.2.val,hRQ⟩
      have hqi : l i=q.1 := Subtype.ext (congrArg (fun q : ↥A=>q.val) (L.apply_symm_apply ⟨q.1.val,hLQ⟩))
      have hqj : r j=q.2 := Subtype.ext (congrArg (fun q : ↥B=>q.val) (R.apply_symm_apply ⟨q.2.val,hRQ⟩))
      refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Prod.ext hqi hqj⟩
      have HH : matchingLinkAdj ed a b (.inl q.1) (.inr q.2) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp H).1).2
      change decide (matchingLinkAdj ed a b (.inl (l i)) (.inr (r j)))=true
      rw [hqi,hqj]
      exact decide_eq_true HH
  have hLinkCount : (samplingB6BoolLinks T).card=5 := by
    rw [← Finset.card_image_of_injective _ Hphi,hLinkSet,hCount]
  have hDegree (v : ↥a ⊕ ↥b) (H : linkComponentMk ed a b v=C) : (gainActualNbr ed a b v).card ≤ 2 := by
    have HH := hRanks v H
    cases v with
    | inl q =>
      rw [gain_actual_nbr_left_card]
      exact (gain_degree_at_most_rank ed b q.val hb).trans_eq HH
    | inr q =>
      rw [gain_actual_nbr_right_card]
      exact (gain_degree_at_most_rank ed a q.val ha).trans_eq HH
  have hRow (i : Fin 3) : (samplingB6Row T i).card ≤ 2 :=
    (Finset.card_le_card_of_injOn (t:=gainActualNbr ed a b (.inl (l i)))
      (fun j=>Sum.inr (r j))
      (fun j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (Finset.mem_filter.mp hj).2⟩)
      (fun j _ k _ H=>hRi (Sum.inr.inj H))).trans (hDegree _ (HL i))
  have hCol (j : Fin 3) : (samplingB6Col T j).card ≤ 2 :=
    (Finset.card_le_card_of_injOn (t:=gainActualNbr ed a b (.inr (r j)))
      (fun i=>Sum.inl (l i))
      (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,matchingLinkAdj_symmetric ed a b
        (of_decide_eq_true (Finset.mem_filter.mp hi).2)⟩)
      (fun i _ k _ H=>hLi (Sum.inl.inj H))).trans (hDegree _ (HR j))
  have hSize : 4<(actualComponentVertices ed a b C).card := by
    rw [sampling_component_card_side_sum,hA,hB]
    decide
  have hQuad (i i' j j' : Fin 3) (hi : i≠i') (hj : j≠j') :
      ¬(T i j=true ∧ T i j'=true ∧ T i' j=true ∧ T i' j'=true) := by
    rintro ⟨h₀,h₁,h₂,h₃⟩
    exact sampling_b6_no_four_cycle ed a b C (l i) (l i') (r j) (r j')
      (fun H=>hi (hLi H)) (fun H=>hj (hRi H)) (HL i) hSize hDegree
      ⟨of_decide_eq_true h₀,of_decide_eq_true h₁,of_decide_eq_true h₂,of_decide_eq_true h₃⟩
  obtain ⟨lp,rp,H⟩ := sampling_b6_bipartite_pattern T hLinkCount hRow hCol hQuad
  refine ⟨lp.trans L,rp.trans R,?_⟩
  intro i j
  have HH := H i j
  change decide (matchingLinkAdj ed a b (.inl (l (lp i))) (.inr (r (rp j))))=true↔_ at HH
  rw [decide_eq_true_eq] at HH
  exact HH

#print axioms actual_B6_has_ordered_tagged_path
end
end FKS
