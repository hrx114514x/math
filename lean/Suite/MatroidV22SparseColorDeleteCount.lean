import Suite.MatroidV22SparseFrugalInput

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E G : Type} [DecidableEq E] [DecidableEq G]

/-- For an actual top-dimensional face on colors A, the codimension-one
color trace A.erase j is realized by one deletion if the face is
rainbow, and otherwise by zero or two deletions. -/
theorem sparse_color_delete_count
    (color : E → G) (A : Finset G) (j : G) (hj : j∈A)
    (T : Finset E) (hCard : T.card=A.card) (hImage : T.image color⊆A) :
    let K := T.filter (fun e => (T.erase e).image color=A.erase j)
    (T.image color=A → K.card=1) ∧
      (T.image color≠A → K.card=0 ∨ K.card=2) := by
  classical
  let B := A.erase j
  let K := T.filter (fun e => (T.erase e).image color=B)
  have hRepl (a : E) (ha : a∈T) : T.image color=insert (color a) ((T.erase a).image color) := by
    rw [← Finset.image_insert,Finset.insert_erase ha]
  constructor
  · intro h
    have hInj : Set.InjOn color (↑T : Set E) := Finset.card_image_iff.mp (by rw [h,hCard])
    have hJ : j∈T.image color := h.symm ▸ hj
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hJ
    have haK : a∈K := by
      refine Finset.mem_filter.mpr ⟨ha,?_⟩
      ext c
      constructor
      · intro hc
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
        have hvt := (Finset.mem_erase.mp hv).2
        have hV : color v≠j := fun he =>
          (Finset.mem_erase.mp hv).1 (hInj hvt ha (he.trans hea.symm))
        exact Finset.mem_erase.mpr ⟨hV,h ▸ Finset.mem_image_of_mem _ hvt⟩
      · intro hc
        obtain ⟨hcj,hcA⟩ := Finset.mem_erase.mp hc
        obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (h.symm ▸ hcA)
        exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨fun he' =>
          hcj (he.symm.trans (he' ▸ hea)),hv⟩,he⟩
    apply Finset.card_eq_one.mpr
    refine ⟨a,?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨hb,hEq⟩ := Finset.mem_filter.mp hb
      have hu := hRepl b hb
      rw [h,hEq] at hu
      have hj' : j∈insert (color b) B := hu ▸ hj
      have hje : j=color b := (Finset.mem_insert.mp hj').resolve_right (Finset.not_mem_erase _ _)
      have hbj : color b=j := hje.symm
      exact Finset.mem_singleton.mpr (hInj hb ha (hbj.trans hea.symm))
    · intro hb
      obtain rfl := Finset.mem_singleton.mp hb
      exact haK
  · intro h
    by_cases he : K.Nonempty
    · obtain ⟨a,ha⟩ := he
      obtain ⟨hat,hak⟩ := Finset.mem_filter.mp ha
      have hImB : T.image color=B := by
        have hh := hRepl a hat
        rw [hak] at hh
        have hjNot : color a≠j := fun hc => h (by rw [hh,hc,Finset.insert_erase hj])
        have hA : color a∈A := hImage (Finset.mem_image_of_mem _ hat)
        rw [hh,Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hjNot,hA⟩)]
      have hInj : Set.InjOn color (↑(T.erase a) : Set E) := by
        apply Finset.card_image_iff.mp
        rw [hak,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hat,hCard]
      have hColorA : color a∈(T.erase a).image color :=
        hak.symm ▸ hImB ▸ Finset.mem_image_of_mem color hat
      obtain ⟨b,hbt,hba⟩ := Finset.mem_image.mp hColorA
      have hab : a≠b := Ne.symm (Finset.mem_erase.mp hbt).1
      have hbK : b∈K := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hbt).2,?_⟩
        ext c
        constructor
        · intro hc
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
          exact hImB ▸ Finset.mem_image_of_mem color (Finset.mem_erase.mp hv).2
        · intro hc
          obtain ⟨v,hv,hvc⟩ := Finset.mem_image.mp (hak.symm ▸ hc)
          by_cases h : v=b
          · subst v
            exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hab,hat⟩,hba.symm.trans hvc⟩
          · exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨h,(Finset.mem_erase.mp hv).2⟩,hvc⟩
      have hK : K={a,b} := by
        ext t
        constructor
        · intro ht
          by_cases hta : t=a
          · exact Finset.mem_insert.mpr (Or.inl hta)
          · by_cases htb : t=b
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr htb))
            · exfalso
              obtain ⟨htt,hErase⟩ := Finset.mem_filter.mp ht
              have htColor : color t∈B := hImB ▸ Finset.mem_image_of_mem _ htt
              obtain ⟨v,hv,hvt⟩ := Finset.mem_image.mp (hErase.symm ▸ htColor)
              have htEa : t∈T.erase a := Finset.mem_erase.mpr ⟨hta,htt⟩
              by_cases hva : v=a
              · subst v
                exact htb (hInj htEa hbt (hvt.symm.trans hba.symm))
              · exact (Finset.mem_erase.mp hv).1
                  (hInj (Finset.mem_erase.mpr ⟨hva,(Finset.mem_erase.mp hv).2⟩) htEa hvt)
        · intro ht
          rcases Finset.mem_insert.mp ht with rfl|ht
          · exact ha
          · obtain rfl := Finset.mem_singleton.mp ht
            exact hbK
      exact Or.inr (Finset.card_eq_two.mpr ⟨a,b,hab,hK⟩)
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he))

#print axioms sparse_color_delete_count
end
end MatroidBounds
