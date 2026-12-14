import Suite.MatroidV10RigidityExactPlane

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

/-- One standard finite incidence definition of a projective plane of order
    d≥2: the two unique incidence axioms and each line has d+1 points. -/
def HasFiniteProjectivePlane (d : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (onLine : P → L → Prop),
    (∀ l, ∃ pts : Finset P, pts.card=d+1 ∧ ∀ p, p∈pts ↔ onLine p l) ∧
    (∀ a b, a≠b → ∃! l, onLine a l ∧ onLine b l) ∧
    (∀ l m, l≠m → ∃! p, onLine p l ∧ onLine p m) ∧
    Fintype.card L=d*d+d+1

/-- Add the missing point and its d+1 incident lines. This turns the
    finite truncated incidence from local rigidity into a genuine plane. -/
theorem complete_truncated_projective_plane {E V C : Type}
    [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (edge : E → Finset V) (col : V → C) (d : ℕ)
    (hC : Fintype.card C=d+1) (hE : Fintype.card E=d*d)
    (hSize : ∀ e, (edge e).card=d+1)
    (hCol : ∀ e c, ∃! v, v∈edge e ∧ col v=c)
    (hLin : ∀ e f, e≠f → (edge e∩edge f).card=1)
    (hUsed : ∀ c, (usedColorPoints edge col c).card=d)
    (hPair : ∀ a b, (∃ e, a∈edge e) → (∃ e, b∈edge e) → col a≠col b →
      ∃! e, a∈edge e ∧ b∈edge e) :
    HasFiniteProjectivePlane d := by
  classical
  let U := {v : V // ∃ e, v∈edge e}
  let P := Option U
  let L := E ⊕ C
  let on : P → L → Prop
    | none, .inl _ => False
    | none, .inr _ => True
    | some p, .inl e => p.val∈edge e
    | some p, .inr c => col p.val=c
  let embed (s : Finset V) (hs : ∀ v∈s, ∃ e, v∈edge e) : Finset P :=
    (s.attach).image (fun v => some (⟨v.val,hs v.val v.property⟩ : U))
  have hEmbedEq (s : Finset V) (hs : ∀ v∈s, ∃ e, v∈edge e) (v : U) :
      some v∈embed s hs ↔ v.val∈s := by
    unfold embed
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u,_,hu⟩
      have hv : u.val=v.val := congrArg Subtype.val (Option.some.inj hu)
      exact hv ▸ u.property
    · intro hv
      exact ⟨⟨v.val,hv⟩,Finset.mem_attach _ _,rfl⟩
  have hEmbedNone (s : Finset V) (hs : ∀ v∈s, ∃ e, v∈edge e) : none∉embed s hs := by
    intro he
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp he
    cases hv
  have hEmbedCard (s : Finset V) (hs : ∀ v∈s, ∃ e, v∈edge e) :
      (embed s hs).card=s.card := by
    let f (v : {v // v∈s}) : P := some (⟨v.val,hs v.val v.property⟩ : U)
    have hi : Function.Injective f := by
      intro a b h
      change some (⟨a.val,hs a.val a.property⟩ : U) = some (⟨b.val,hs b.val b.property⟩ : U) at h
      apply Subtype.ext
      exact congrArg (fun t : U => t.val) (Option.some.inj h)
    change (s.attach.image f).card=s.card
    rw [Finset.card_image_of_injective _ hi,Finset.card_attach]
  refine ⟨P,L,inferInstance,inferInstance,on,?_,?_,?_,?_⟩
  · rintro (e|c)
    · let hs (v : V) (hv : v∈edge e) : ∃ f, v∈edge f := ⟨e,hv⟩
      refine ⟨embed (edge e) hs,(hEmbedCard _ _).trans (hSize e),?_⟩
      intro p
      cases p with
      | none => exact iff_false_intro (hEmbedNone _ _)
      | some v => exact hEmbedEq _ _ v
    · let s := usedColorPoints edge col c
      let hs (v : V) (hv : v∈s) : ∃ e, v∈edge e := (Finset.mem_filter.mp hv).2.1
      refine ⟨insert none (embed s hs),?_,?_⟩
      · rw [Finset.card_insert_of_not_mem (hEmbedNone _ _),hEmbedCard]
        exact congrArg (·+1) (hUsed c)
      · intro p
        cases p with
        | none => simp [on]
        | some v =>
          change some v∈insert none (embed s hs) ↔ col v.val=c
          rw [Finset.mem_insert,hEmbedEq]
          simp [s,usedColorPoints,v.property]
  · intro a b hne
    cases a with
    | none =>
      cases b with
      | none => exact (hne rfl).elim
      | some b =>
        refine ⟨Sum.inr (col b.val),⟨trivial,rfl⟩,?_⟩
        rintro (e|c) h
        · exact h.1.elim
        · exact congrArg Sum.inr h.2.symm
    | some a =>
      cases b with
      | none =>
        refine ⟨Sum.inr (col a.val),⟨rfl,trivial⟩,?_⟩
        rintro (e|c) h
        · exact h.2.elim
        · exact congrArg Sum.inr h.1.symm
      | some b =>
        by_cases hSame : col a.val=col b.val
        · refine ⟨Sum.inr (col a.val),⟨rfl,hSame.symm⟩,?_⟩
          rintro (e|c) h
          · obtain ⟨v,hv,hUni⟩ := hCol e (col b.val)
            have hEq := (hUni a.val ⟨h.1,hSame⟩).trans (hUni b.val ⟨h.2,rfl⟩).symm
            exact (hne (congrArg some (Subtype.ext hEq))).elim
          · exact congrArg Sum.inr h.1.symm
        · obtain ⟨e,he,hUni⟩ := hPair a.val b.val a.property b.property hSame
          refine ⟨Sum.inl e,he,?_⟩
          rintro (f|c) h
          · exact congrArg Sum.inl (hUni f h)
          · exact (hSame (h.1.trans h.2.symm)).elim
  · intro l m hne
    cases l with
    | inl e =>
      cases m with
      | inl f =>
        obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (hLin e f (fun h => hne (congrArg Sum.inl h)))
        have hBoth : v∈edge e ∧ v∈edge f := Finset.mem_inter.mp (by rw [hv]; simp)
        let u : U := ⟨v,⟨e,hBoth.1⟩⟩
        refine ⟨some u,hBoth,?_⟩
        rintro (_|w) h
        · exact h.1.elim
        · have hh : w.val∈edge e∩edge f := Finset.mem_inter.mpr h
          rw [hv,Finset.mem_singleton] at hh
          exact congrArg some (Subtype.ext hh)
      | inr c =>
        obtain ⟨v,hv,hUni⟩ := hCol e c
        let u : U := ⟨v,⟨e,hv.1⟩⟩
        refine ⟨some u,hv,?_⟩
        rintro (_|w) h
        · exact h.1.elim
        · exact congrArg some (Subtype.ext (hUni w.val h))
    | inr c =>
      cases m with
      | inl e =>
        obtain ⟨v,hv,hUni⟩ := hCol e c
        let u : U := ⟨v,⟨e,hv.1⟩⟩
        refine ⟨some u,⟨hv.2,hv.1⟩,?_⟩
        rintro (_|w) h
        · exact h.2.elim
        · exact congrArg some (Subtype.ext (hUni w.val ⟨h.2,h.1⟩))
      | inr c' =>
        refine ⟨none,⟨trivial,trivial⟩,?_⟩
        rintro (_|w) h
        · rfl
        · exact (hne (congrArg Sum.inr (h.1.symm.trans h.2))).elim
  · change Fintype.card (E ⊕ C)=_
    rw [Fintype.card_sum,hE,hC]
    omega

#print axioms complete_truncated_projective_plane
end
end MatroidBounds
