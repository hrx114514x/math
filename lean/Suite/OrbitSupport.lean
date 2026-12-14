import Suite.OrbitDistribution

namespace BHWitness.OrbitDistribution
set_option maxHeartbeats 0

theorem first_type_kept (k : Level) : takeType k 0 = true := by
  fin_cases k <;> decide +kernel

theorem levels_distinguished :
    ∀ k l : Level, k ≠ l → ∃ j : T, takeType k j ≠ takeType l j := by
  decide +kernel

theorem every_shift_atom_nonempty (r : Q) (k : Level) :
    (atom (some (r,k))).Nonempty :=
  ⟨(0, off 0+r), (shifted_mem _ _ _).mpr ⟨first_type_kept k,rfl⟩⟩

theorem exact_support_count : (Finset.univ.image atom).card = 597 := by
  rw [Finset.card_image_of_injective, Finset.card_univ, state_count]
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some q =>
      obtain ⟨s,l⟩ := q
      have he := every_shift_atom_nonempty s l
      rw [← h] at he
      exact False.elim ((Finset.not_nonempty_empty) he)
  | some p =>
    obtain ⟨r,k⟩ := p
    cases b with
    | none =>
      have he := every_shift_atom_nonempty r k
      rw [h] at he
      exact False.elim ((Finset.not_nonempty_empty) he)
    | some q =>
      obtain ⟨s,l⟩ := q
      have mem0 : (0, off 0+r) ∈ atom (some (r,k)) :=
        (shifted_mem _ _ _).mpr ⟨first_type_kept k,rfl⟩
      rw [h] at mem0
      have h₀ : off 0 + r = off 0 + s := ((shifted_mem _ _ _).mp mem0).2
      have hrs : r = s := add_left_cancel h₀
      subst s
      have hkl : k = l := by
        by_contra hn
        obtain ⟨j,hj⟩ := levels_distinguished k l hn
        apply hj
        have he :
            (j,off j+r) ∈ atom (some (r,k)) ↔
              (j,off j+r) ∈ atom (some (r,l)) := by rw [h]
        simpa only [shifted_mem, Prod.fst, Prod.snd, and_true, eq_self,
          ← Bool.eq_iff_iff] using he
      subst l
      rfl

#print axioms exact_support_count
end BHWitness.OrbitDistribution
