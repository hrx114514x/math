import Suite.FKSSamplingLinkWedge
import Suite.FKSGroupGainBlockerMoment

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_link_component_large_iff (ed : E→Finset V) (a b : Finset E)
    (e : ↥a) (f : ↥b) (hEF : matchingLinkAdj ed a b (.inl e) (.inr f)) :
    3≤(actualComponentVertices ed a b (linkComponentMk ed a b (.inl e))).card ↔
      2≤(blockers ed a f.1).card ∨ 2≤(blockers ed b e.1).card := by
  classical
  let u : ↥a ⊕ ↥b := .inl e
  let v : ↥a ⊕ ↥b := .inr f
  let U := actualComponentVertices ed a b (linkComponentMk ed a b u)
  have hEU : u∈U := by simp [U,actualComponentVertices]
  have hFV : v∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quot.sound hEF).symm⟩
  have he : e.1∈blockers ed a f.1 := by
    refine Finset.mem_filter.mpr ⟨e.2,?_⟩
    exact fun H=> (Finset.not_disjoint_iff_nonempty_inter.mpr hEF) H.symm
  have hf : f.1∈blockers ed b e.1 := by
    refine Finset.mem_filter.mpr ⟨f.2,?_⟩
    exact fun H=> (Finset.not_disjoint_iff_nonempty_inter.mpr hEF) H
  change 3≤U.card ↔ _
  constructor
  · intro h3
    by_contra H
    have HA : (blockers ed a f.1).card ≤ 1 := by
      by_contra! h
      exact H (Or.inl h)
    have HB : (blockers ed b e.1).card ≤ 1 := by
      by_contra! h
      exact H (Or.inr h)
    have ESA : blockers ed a f.1={e.1} := by
      apply le_antisymm _ (Finset.singleton_subset_iff.mpr he)
      intro g hg
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp HA g hg e.1 he)
    have FSB : blockers ed b e.1={f.1} := by
      apply le_antisymm _ (Finset.singleton_subset_iff.mpr hf)
      intro g hg
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp HB g hg f.1 hf)
    let Q : Finset (↥a ⊕ ↥b) := {u,v}
    have hStay (x y : ↥a ⊕ ↥b) (hxy : matchingLinkAdj ed a b x y) (hx : x∈Q) : y∈Q := by
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      rcases hx with rfl|rfl
      · cases y with
        | inl y => exact False.elim hxy
        | inr y =>
          have hm : y.1∈blockers ed b e.1 := Finset.mem_filter.mpr
            ⟨y.2,fun HD => (Finset.not_disjoint_iff_nonempty_inter.mpr hxy) HD⟩
          rw [FSB] at hm
          exact Or.inr (congrArg Sum.inr (Subtype.ext (Finset.mem_singleton.mp hm)))
      · cases y with
        | inr y => exact False.elim hxy
        | inl y =>
          have hm : y.1∈blockers ed a f.1 := Finset.mem_filter.mpr
            ⟨y.2,fun HD => (Finset.not_disjoint_iff_nonempty_inter.mpr hxy) HD.symm⟩
          rw [ESA] at hm
          exact Or.inl (congrArg Sum.inl (Subtype.ext (Finset.mem_singleton.mp hm)))
    have hStep (x y : ↥a ⊕ ↥b) (hxy : Relation.EqvGen (matchingLinkAdj ed a b) x y) : x∈Q ↔ y∈Q := by
      induction hxy with
      | rel x y h => exact ⟨hStay x y h,hStay y x (matchingLinkAdj_symmetric ed a b h)⟩
      | refl x => exact Iff.rfl
      | symm x y _ H => exact H.symm
      | trans x y z _ _ H J => exact H.trans J
    have HU : U⊆Q := by
      intro w hw
      have Hq := (Finset.mem_filter.mp hw).2
      exact (hStep w u ((linkComponentMk_eq_iff ed a b w u).mp Hq)).mpr (by simp [Q])
    have hQ : Q.card=2 := by simp [Q,u,v,Finset.card_pair]
    have HC := Finset.card_le_card HU
    omega
  · rintro (HA|HB)
    · have HN : ¬blockers ed a f.1⊆{e.1} := by
        intro H
        have h := Finset.card_le_card H
        simp only [Finset.card_singleton] at h
        omega
      obtain ⟨g,hg,hne⟩ := Finset.not_subset.mp HN
      obtain ⟨hga,hgv⟩ := Finset.mem_filter.mp hg
      let w : ↥a ⊕ ↥b := .inl ⟨g,hga⟩
      have hwv : matchingLinkAdj ed a b w v := Finset.not_disjoint_iff_nonempty_inter.mp (fun HD=>hgv HD.symm)
      have hwU : w∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quot.sound hwv).trans (Quot.sound hEF).symm⟩
      have huw : u≠w := by
        intro H
        exact hne (Finset.mem_singleton.mpr (congrArg Subtype.val (Sum.inl.inj H)).symm)
      have HQ : ({u,v,w} : Finset (↥a ⊕ ↥b)).card=3 := by
        simp [u,v,w,Finset.card_insert_of_not_mem,Finset.card_pair,huw]
      rw [← HQ]
      exact Finset.card_le_card (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hEU (And.intro hFV hwU))
    · have HN : ¬blockers ed b e.1⊆{f.1} := by
        intro H
        have h := Finset.card_le_card H
        simp only [Finset.card_singleton] at h
        omega
      obtain ⟨g,hg,hne⟩ := Finset.not_subset.mp HN
      obtain ⟨hgb,hgu⟩ := Finset.mem_filter.mp hg
      let w : ↥a ⊕ ↥b := .inr ⟨g,hgb⟩
      have huw : matchingLinkAdj ed a b u w := Finset.not_disjoint_iff_nonempty_inter.mp hgu
      have hwU : w∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quot.sound huw).symm⟩
      have hvw : v≠w := by
        intro H
        exact hne (Finset.mem_singleton.mpr (congrArg Subtype.val (Sum.inr.inj H)).symm)
      have HQ : ({u,v,w} : Finset (↥a ⊕ ↥b)).card=3 := by
        simp [u,v,w,Finset.card_insert_of_not_mem,Finset.card_pair,hvw]
      rw [← HQ]
      exact Finset.card_le_card (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hEU (And.intro hFV hwU))

#print axioms gain_link_component_large_iff
end
end FKS
