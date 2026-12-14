import Suite.FKSGroupGainActualAbsorb
import Suite.FKSGroupGainComponentLinkSize
import Suite.FKSSamplingThresholdGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_nonisolated_link_count_is_component_count
    (ed : E→Finset V) (H s t : Finset E) :
    (gainNonIsolatedLinks ed H s t:ℝ)=nontrivialLinkCount ed (s∩H) (t∩H) := by
  classical
  let a := s∩H
  let b := t∩H
  let K := (listedMatchingComponents ed a b).filter
    (fun C=>3≤(actualComponentVertices ed a b C).card)
  let g (p : ↥a × ↥b) := linkComponentMk ed a b (.inl p.1)
  let L := (taggedMatchingLinks ed a b).filter (fun p=>g p∈K)
  have Hbig (p : ↥a × ↥b) (hp : matchingLinkAdj ed a b (.inl p.1) (.inr p.2)) :
      g p∈K ↔ 2≤(blockers ed a p.2.1).card ∨ 2≤(blockers ed b p.1.1).card := by
    change g p∈(listedMatchingComponents ed a b).filter _ ↔ _
    rw [Finset.mem_filter]
    have HK : g p∈listedMatchingComponents ed a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [HK,true_and]
    exact gain_link_component_large_iff ed a b p.1 p.2 hp
  have HL : (L.card:ℝ)=nontrivialLinkCount ed a b := by
    have Hf : L.card=∑ C∈K,(L.filter (fun p=>g p=C)).card :=
      Finset.card_eq_sum_card_fiberwise (f:=g) (fun p hp=>(Finset.mem_filter.mp hp).2)
    rw [Hf]
    push_cast
    unfold nontrivialLinkCount
    apply Finset.sum_congr rfl
    intro C hC
    have HC : L.filter (fun p=>g p=C)=actualComponentLinks ed a b C := by
      ext p
      simp only [L,actualComponentLinks,Finset.mem_filter]
      change (_ ∧ g p∈K) ∧ g p=C ↔ _ ∧ g p=C
      constructor
      · rintro ⟨⟨pL,_⟩,pC⟩
        exact ⟨pL,pC⟩
      · rintro ⟨pL,pC⟩
        exact ⟨⟨pL,pC.symm ▸ hC⟩,pC⟩
    rw [HC]
  have HS : L=(Finset.univ : Finset (↥a × ↥b)).filter (fun p=>
      ¬Disjoint (ed p.2.1) (ed p.1.1) ∧
      (2≤(blockers ed a p.2.1).card ∨ 2≤(blockers ed b p.1.1).card)) := by
    ext p
    simp only [L,taggedMatchingLinks,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hp,hK⟩
      exact ⟨fun HD=>(Finset.not_disjoint_iff_nonempty_inter.mpr hp) HD.symm,(Hbig p hp).mp hK⟩
    · rintro ⟨hp,hK⟩
      have h := Finset.not_disjoint_iff_nonempty_inter.mp (fun HD=>hp HD.symm)
      exact ⟨h,(Hbig p h).mpr hK⟩
  rw [← HL,HS,← Finset.sum_boole,Fintype.sum_prod_type]
  let F (l r : E) : ℝ := if ¬Disjoint (ed r) (ed l) ∧
      (2≤(blockers ed a r).card ∨ 2≤(blockers ed b l).card) then 1 else 0
  change (gainNonIsolatedLinks ed H s t:ℝ)=(∑ l : ↥a, ∑ r : ↥b,F l.1 r.1)
  have Hconv : (∑ l : ↥a, ∑ r : ↥b,F l.1 r.1)=∑ l∈a, ∑ r∈b,F l r := by
    calc
      _ = ∑ l : ↥a, ∑ r∈b,F l.1 r := by
        apply Finset.sum_congr rfl
        intro l _
        exact (Finset.sum_subtype b (fun _ => Iff.rfl) (F l.1)).symm
      _ = _ := (Finset.sum_subtype a (fun _ => Iff.rfl) (fun l => ∑ r∈b,F l r)).symm
  rw [Hconv,Finset.sum_comm]
  unfold gainNonIsolatedLinks
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  change (((blockers ed a r).filter (fun l =>
    2≤(blockers ed a r).card ∨ 2≤(blockers ed b l).card)).card:ℝ)=∑ l∈a,F l r
  have Hfilter : (blockers ed a r).filter (fun l =>
    2≤(blockers ed a r).card ∨ 2≤(blockers ed b l).card) =
    a.filter (fun l => ¬Disjoint (ed r) (ed l) ∧
      (2≤(blockers ed a r).card ∨ 2≤(blockers ed b l).card)) := by
    conv_lhs =>
      arg 2
      unfold blockers
    exact Finset.filter_filter _ _ _
  rw [Hfilter,← Finset.sum_boole]

theorem gain_expected_nonisolated_links_is_threshold
    (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) :
    gainExpectedNonIsolatedLinks ed (priceHigh h τ Finset.univ) p=
      thresholdNontrivialLinks ed h τ p := by
  unfold gainExpectedNonIsolatedLinks thresholdNontrivialLinks independentMean
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc,gain_nonisolated_link_count_is_component_count,← gain_high_cut_as_inter h τ s,
      ← gain_high_cut_as_inter h τ t]

#print axioms gain_expected_nonisolated_links_is_threshold
end
end FKS
