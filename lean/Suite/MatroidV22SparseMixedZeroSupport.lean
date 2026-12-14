import Suite.MatroidV22SparseMixedNoPlane

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

/-- Restore all zero-mass coordinates after a weighted transversal
transfer; they never need to be in the returned independent set. -/
theorem sparse_mixed_restore_zero_support
    (part : C→E→B) (r : C×B→Finset E→ℕ)
    (hr0 : ∀ i,r i ∅=0) (hrC : ∀ i S,r i S≤S.card)
    (hrM : ∀ i,∀ ⦃S T⦄,S⊆T → r i S≤r i T)
    (hrS : ∀ i S T,r i (S∪T)+r i (S∩T)≤r i S+r i T)
    (retained : C→B→Prop) (adj : C→B→E→V→Prop)
    (hMatch : ∀ c b,¬retained c b → ∀ S,(∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E→Option V,Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c b e v))
    (x q : E→ℝ) (hx : ∀ e,0≤x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (m : ℕ) (hCount : ∀ e,((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card≤m)
    (β : ℝ)
    (hPositive : ∀ (F : Type) [Fintype F] [DecidableEq F] (p : C→F→B)
      (R : C×B→Finset F→ℕ) (hR : FiniteRankAxioms R) (D : C→B→F→V→Prop),
      (∀ c b,¬retained c b → ∀ S,(∀ e∈S,p c e=b) →
        (R (c,b) S=S.card ↔ ∃ a : F→Option V,Set.InjOn a (↑S : Set F) ∧
          ∀ e∈S,∃ v,a e=some v ∧ D c b e v)) →
      (∀ f,((Finset.univ : Finset C).filter (fun c => retained c (p c f))).card≤m) →
      ∀ (y price : F→ℝ),(∀ e,0<y e) →
        (∀ c A,rankLoad y A≤sparseDirectRank p R c A) →
        ∃ S : Finset F,(∀ c,sparseDirectRank p R c S=S.card) ∧
          (∑ e : F,price e*y e)≤β*rankLoad price S) :
    ∃ S : Finset E,(∀ c,sparseDirectRank part r c S=S.card) ∧
      (∑ e : E,q e*x e)≤β*rankLoad q S := by
  classical
  let U := (Finset.univ : Finset E).filter (fun e => 0<x e)
  let F := {e // e∈U}
  let π : F ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  letI : Fintype F := Fintype.ofFinset U (fun _ => Iff.rfl)
  let p (c : C) (a : F) := part c (π a)
  let keep (i : C×B) (S : Finset F) := S.filter (fun a => p i.1 a=i.2)
  let drop (i : C×B) (S : Finset F) := S.filter (fun a => p i.1 a≠i.2)
  let R (i : C×B) (S : Finset F) := r i ((keep i S).map π)+(drop i S).card
  let D (c : C) (b : B) (a : F) := adj c b (π a)
  have hOwn (i : C×B) (S : Finset F) (h : ∀ a∈S,p i.1 a=i.2) :
      R i S=r i (S.map π) := by
    have hl : keep i S=S := Finset.filter_true_of_mem h
    have hr : drop i S=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro a ha
      exact (Finset.mem_filter.mp ha).2 (h _ (Finset.mem_filter.mp ha).1)
    simp [R,hl,hr]
  have hLocal (a : F) (c : C) : r (c,p c a) {π a}=1 := by
    have hsum : sparseDirectRank part r c {π a}=r (c,p c a) {π a} :=
      direct_sum_same_part_rank (part c) (fun b => r (c,b)) _ (fun _ => rfl) (fun _ => hr0 _) _ _
        (fun e he => (Finset.mem_singleton.mp he).symm ▸ rfl)
    have hp := (Finset.mem_filter.mp a.property).2
    have hh := hFeas c {π a}
    rw [hsum] at hh
    have hC := hrC (c,p c a) {π a}
    have hn : r (c,p c a) {π a}≠0 := by
      intro he
      rw [he] at hh
      exact (not_le_of_gt hp) (by simpa [rankLoad,π] using hh)
    simp only [Finset.card_singleton] at hC
    omega
  have hR : FiniteRankAxioms R := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; simp [R,keep,drop,hr0]
    · intro i S
      have hC := hrC i ((keep i S).map π)
      rw [Finset.card_map] at hC
      exact (Nat.add_le_add_right hC _).trans_eq (Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun a => p i.1 a=i.2))
    · intro i a
      by_cases h : p i.1 a=i.2
      · rw [hOwn i {a} (by simpa using h)]
        rw [Finset.map_singleton]
        change r (i.1,i.2) {π a}=1
        rw [← h]
        exact hLocal a i.1
      · have he : keep i {a}=∅ := by
          ext b
          simp only [keep,Finset.mem_filter,Finset.mem_singleton,Finset.not_mem_empty,iff_false]
          exact fun hh => h (hh.1 ▸ hh.2)
        have hf : drop i {a}={a} := Finset.filter_true_of_mem (by simpa using h)
        simp [R,he,hf,hr0]
    · intro i S T h
      exact Nat.add_le_add (hrM i (Finset.map_subset_map.mpr (Finset.filter_subset_filter _ h)))
        (Finset.card_le_card (Finset.filter_subset_filter _ h))
    · intro i S T
      have hU (P : F→Prop) [DecidablePred P] :
          (S∪T).filter P=S.filter P∪T.filter P := by
        ext a
        simp only [Finset.mem_filter,Finset.mem_union]
        tauto
      have hI (P : F→Prop) [DecidablePred P] :
          (S∩T).filter P=S.filter P∩T.filter P := by
        ext a
        simp only [Finset.mem_filter,Finset.mem_inter]
        tauto
      have h₂ := hrS i ((keep i S).map π) ((keep i T).map π)
      have h₃ := Finset.card_union_add_card_inter (drop i S) (drop i T)
      change r i (((S∪T).filter (fun a => p i.1 a=i.2)).map π)+((S∪T).filter (fun a => p i.1 a≠i.2)).card+
        (r i (((S∩T).filter (fun a => p i.1 a=i.2)).map π)+((S∩T).filter (fun a => p i.1 a≠i.2)).card) ≤ _
      rw [hU,hU,hI,hI,Finset.map_union,Finset.map_inter]
      change r i ((keep i S).map π ∪ (keep i T).map π)+((drop i S)∪(drop i T)).card+
        (r i ((keep i S).map π ∩ (keep i T).map π)+((drop i S)∩(drop i T)).card) ≤
        (r i ((keep i S).map π)+(drop i S).card)+(r i ((keep i T).map π)+(drop i T).card)
      omega
  have hsum (c : C) (S : Finset F) : sparseDirectRank p R c S=sparseDirectRank part r c (S.map π) := by
    unfold sparseDirectRank
    apply Finset.sum_congr rfl
    intro b _
    rw [hOwn (c,b) _ (fun a ha => (Finset.mem_filter.mp ha).2)]
    congr 1
    ext e
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hb⟩
    · rintro ⟨⟨a,ha,rfl⟩,hb⟩
      exact ⟨a,⟨ha,hb⟩,rfl⟩
  have hM (c : C) (b : B) (hb : ¬retained c b) (S : Finset F) (hS : ∀ e∈S,p c e=b) :
      R (c,b) S=S.card ↔ ∃ a : F→Option V,Set.InjOn a (↑S : Set F) ∧
        ∀ e∈S,∃ v,a e=some v ∧ D c b e v := by
    have hS' (e : E) (he : e∈S.map π) : part c e=b := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact hS a ha
    rw [hOwn (c,b) S hS]
    constructor
    · intro h
      have hh : r (c,b) (S.map π)=(S.map π).card := h.trans (Finset.card_map π).symm
      obtain ⟨a,ha,hA⟩ := (hMatch c b hb (S.map π) hS').mp hh
      exact ⟨a ∘ π,(fun f hf g hg hfg => π.injective
        (ha (Finset.mem_map_of_mem π hf) (Finset.mem_map_of_mem π hg) hfg)),
        fun f hf => hA _ (Finset.mem_map_of_mem π hf)⟩
    · rintro ⟨a,ha,hA⟩
      let inv (e : E) : Option V := if he : e∈S.map π then a ((Finset.mem_map.mp he).choose) else none
      have hInv (f : F) (hf : f∈S) : inv (π f)=a f := by
        have hm : π f∈S.map π := Finset.mem_map_of_mem π hf
        unfold inv
        rw [dif_pos hm]
        exact congrArg a (π.injective (Finset.mem_map.mp hm).choose_spec.2)
      have hh := (hMatch c b hb (S.map π) hS').mpr ⟨inv,?_,?_⟩
      · exact hh.trans (Finset.card_map π)
      · intro e he f hf heq
        obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp he
        obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hf
        rw [hInv _ ha',hInv _ hb'] at heq
        exact congrArg π (ha ha' hb' heq)
      · intro e he
        obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp he
        obtain ⟨v,hv,hv'⟩ := hA a' ha'
        exact ⟨v,(hInv a' ha').trans hv,hv'⟩
  obtain ⟨S,hS,hV⟩ := hPositive F p R hR D hM (fun f => hCount (π f)) (x ∘ π) (q ∘ π)
    (fun f => (Finset.mem_filter.mp f.property).2)
    (fun c T => by rw [hsum]; simpa [rankLoad] using hFeas c (T.map π))
  have hU : (Finset.univ : Finset F).map π=U := by
    ext e
    exact ⟨fun h => by obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h; exact a.property,
      fun h => Finset.mem_map.mpr ⟨⟨e,h⟩,Finset.mem_univ _,rfl⟩⟩
  have hSum : (∑ e : E,q e*x e)=∑ e : F,q (π e)*x (π e) := by
    rw [← Finset.sum_map (s := (Finset.univ : Finset F)) (f := fun e => q e*x e),hU]
    apply (Finset.sum_subset (Finset.subset_univ U) _).symm
    intro e _ he
    have hh : ¬0<x e := fun hp => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    rw [le_antisymm (le_of_not_gt hh) (hx e),mul_zero]
  refine ⟨S.map π,fun c => ?_,?_⟩
  · rw [← hsum,Finset.card_map]; exact hS c
  · rw [hSum]
    simpa [rankLoad] using hV

#print axioms sparse_mixed_restore_zero_support
end
end MatroidBounds
