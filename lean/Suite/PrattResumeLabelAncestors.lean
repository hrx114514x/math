import Suite.PrattResumeLabelDownWords

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattDescWord : ℕ→List ℕ→Prop
  | _,[] => True
  | p,r::w => r∈children p ∧ prattDescWord r w

theorem pratt_down_words_mem (p : ℕ) (w : List ℕ) :
    w∈prattDownWords p ↔ prattDescWord p w := by
  induction w generalizing p with
  | nil =>
    rw [prattDownWords]
    split <;> simp [prattDescWord]
  | cons r w ih =>
    by_cases HP : p≤2
    · rw [prattDownWords,if_pos HP]
      constructor
      · simp
      · intro H
        have hr := (child_prime H.1).two_le
        have hlt := child_lt H.1
        omega
    rw [prattDownWords_step p (lt_of_not_ge HP),Finset.mem_insert]
    constructor
    · rintro (H|H)
      · cases H
      · obtain ⟨a,_,HA⟩:=Finset.mem_biUnion.mp H
        obtain ⟨v,HV,HE⟩:=Finset.mem_image.mp HA
        obtain ⟨E₁,E₂⟩:=List.cons.inj HE
        cases E₁
        subst v
        exact ⟨a.property,(ih a.val).mp HV⟩
    · intro H
      exact Or.inr (Finset.mem_biUnion.mpr ⟨⟨r,H.1⟩,Finset.mem_attach _ _,
        Finset.mem_image.mpr ⟨w,(ih r).mpr H.2,rfl⟩⟩)

theorem pratt_down_append (p : ℕ) (u v : List ℕ) :
    prattDescWord p (u++v) ↔ prattDescWord p u ∧ prattDescWord (u.getLastD p) v := by
  induction u generalizing p with
  | nil => simp [prattDescWord]
  | cons a u ih =>
    have E : (a::u).getLastD p=u.getLastD a := by cases u <;> rfl
    rw [List.cons_append,prattDescWord,prattDescWord,ih a,E]
    tauto

def prattOccurrences (p q : ℕ) : Finset (List ℕ) :=
  (prattDownWords p).filter (fun w=>w.getLastD p=q)

/-- Every actual occurrence of q can be extended by its prescribed
    downward pattern, and exactly these extended words are counted. -/
theorem pratt_fixed_ancestor_occurrence_count (p q : ℕ) (v : List ℕ) (hv : prattDescWord q v) :
    ((prattDownWords p).filter (fun z=>∃ u : List ℕ,
      z=u++v ∧ u.getLastD p=q)).card = (prattOccurrences p q).card := by
  classical
  have H : (prattDownWords p).filter (fun z=>∃ u : List ℕ,
      z=u++v ∧ u.getLastD p=q) = (prattOccurrences p q).image (·++v) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzD,u,hu,huq⟩:=Finset.mem_filter.mp hz
      have H := (pratt_down_words_mem p z).mp hzD
      rw [hu,pratt_down_append] at H
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨(pratt_down_words_mem p u).mpr H.1,huq⟩,hu.symm⟩
    · intro hz
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨huD,huq⟩:=Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(pratt_down_words_mem p (u++v)).mpr
        ((pratt_down_append p u v).mpr ⟨(pratt_down_words_mem p u).mp huD,huq ▸ hv⟩),
        ⟨u,rfl,huq⟩⟩
  rw [H,Finset.card_image_of_injective]
  intro a b h
  exact List.append_cancel_right h

#print axioms pratt_fixed_ancestor_occurrence_count
end
end Pratt
