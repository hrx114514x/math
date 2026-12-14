import Suite.MatroidBlockRanks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

namespace MatroidPressure
open scoped BigOperators

def BlockIndep (r : Row) (s : Finset Elem) : Prop :=
  s ⊆ fullRow r ∧ localRank r s = s.card

theorem rank_eq_card_iff (r : Row) (s : Finset Elem) :
    localRank r s = s.card ↔ s.card ≤ 1 ∨
      (r.val % 129 < 3 ∧ s.card = 2 ∧ ∃ e ∈ s, 72 ≤ e.val) := by
  have hf : (s.filter fun e : Elem => 72 ≤ e.val).Nonempty ↔ ∃ e ∈ s, 72 ≤ e.val := by
    simp only [Finset.Nonempty, Finset.mem_filter]
  rw [← hf]
  unfold localRank
  by_cases h0 : s.card = 0
  · simp [h0]
  by_cases h1 : s.card = 1
  · simp [h1]
  have hge : 2 ≤ s.card := by omega
  rw [if_neg h0]
  by_cases hp : r.val % 129 < 3 ∧ (s.filter fun e : Elem => 72 ≤ e.val).Nonempty
  · have hthen : r.val % 129 < 3 ∧ 2 ≤ s.card ∧
        (s.filter fun e : Elem => 72 ≤ e.val).Nonempty := ⟨hp.1,hge,hp.2⟩
    rw [if_pos hthen]
    simp only [hp.1, hp.2, true_and, and_true]
    omega
  · have helse : ¬(r.val % 129 < 3 ∧ 2 ≤ s.card ∧
        (s.filter fun e : Elem => 72 ≤ e.val).Nonempty) := fun H => hp ⟨H.1,H.2.2⟩
    have hR : ¬(r.val % 129 < 3 ∧ s.card = 2 ∧
        (s.filter fun e : Elem => 72 ≤ e.val).Nonempty) := fun H => hp ⟨H.1,H.2.2⟩
    rw [if_neg helse]
    simp only [hR, or_false]
    omega

theorem indep_empty (r : Row) : BlockIndep r ∅ := by
  exact ⟨Finset.empty_subset _, (rank_eq_card_iff r _).mpr (Or.inl (by simp))⟩

theorem indep_subset (r : Row) {s t : Finset Elem} (hsub : t ⊆ s)
    (hs : BlockIndep r s) : BlockIndep r t := by
  refine ⟨hsub.trans hs.1, (rank_eq_card_iff r _).mpr ?_⟩
  have hle := Finset.card_le_card hsub
  rcases (rank_eq_card_iff r s).mp hs.2 with h | h
  · exact Or.inl (hle.trans h)
  · by_cases hsmall : t.card ≤ 1
    · exact Or.inl hsmall
    · have heq : t = s := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq]
      exact Or.inr h

theorem indep_exchange (r : Row) {s t : Finset Elem} (hs : BlockIndep r s)
    (ht : BlockIndep r t) (hcard : s.card < t.card) :
    ∃ e ∈ t, e ∉ s ∧ BlockIndep r (insert e s) := by
  have ht_cases := (rank_eq_card_iff r t).mp ht.2
  obtain ⟨e,he,hes⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
  have hsub (b : Elem) (hb : b ∈ t) : insert b s ⊆ fullRow r :=
    Finset.insert_subset_iff.mpr ⟨ht.1 hb,hs.1⟩
  by_cases h0 : s.card = 0
  · refine ⟨e,he,hes,hsub e he,(rank_eq_card_iff r _).mpr (Or.inl ?_)⟩
    rw [Finset.card_insert_of_not_mem hes,h0]
  have ht₁ : ¬ t.card ≤ 1 := by omega
  obtain ⟨hr,ht₂,hx⟩ := ht_cases.resolve_left ht₁
  have hs₁ : s.card = 1 := by omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hs₁
  by_cases hA : 72 ≤ a.val
  · refine ⟨e,he,hes,hsub e he,(rank_eq_card_iff r _).mpr (Or.inr ⟨hr,?_⟩)⟩
    refine ⟨by rw [Finset.card_insert_of_not_mem hes, hs₁], a, ?_, hA⟩
    simp [ha]
  · obtain ⟨b,hb,hB⟩ := hx
    have hbs : b ∉ s := by
      rw [ha,Finset.mem_singleton]
      intro hb'
      rw [hb'] at hB
      exact hA hB
    exact ⟨b,hb,hbs,hsub b hb,(rank_eq_card_iff r _).mpr
      (Or.inr ⟨hr,by rw [Finset.card_insert_of_not_mem hbs, hs₁],
        b, Finset.mem_insert_self _ _,hB⟩)⟩

/-- The localRank formula really is the maximum cardinality of an
    independent subset in the block. No abstract rank oracle is assumed. -/
theorem realizes_local_rank (r : Row) (s : Finset Elem) (hs : s ⊆ fullRow r) :
    (∀ t ⊆ s, BlockIndep r t → t.card ≤ localRank r s) ∧
    ∃ t ⊆ s, BlockIndep r t ∧ t.card = localRank r s := by
  have hsimp : (s.filter fun e : Elem => 72 ≤ e.val).Nonempty ↔ ∃ e ∈ s, 72 ≤ e.val := by
    simp only [Finset.Nonempty, Finset.mem_filter]
  by_cases h0 : s.card = 0
  · have he := Finset.card_eq_zero.mp h0
    subst s
    simp [indep_empty r, localRank]
  by_cases h2 : r.val % 129 < 3 ∧ 2 ≤ s.card ∧
      (s.filter fun e : Elem => 72 ≤ e.val).Nonempty
  · have hR : localRank r s = 2 := by simp [localRank,h0,h2]
    refine ⟨?_,?_⟩
    · intro t _ ht
      rcases (rank_eq_card_iff r t).mp ht.2 with hh|hh <;> omega
    · obtain ⟨a,ha,haL⟩ := hsimp.mp h2.2.2
      have hcard : ({a} : Finset Elem).card < s.card := by simp; omega
      obtain ⟨b,hb,hbne⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
      have hpair : ({b,a} : Finset Elem).card = 2 := by
        rw [Finset.card_insert_of_not_mem hbne]
        simp
      have hsub : ({b,a} : Finset Elem) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb]
      exact ⟨{b,a},hsub,⟨hsub.trans hs,(rank_eq_card_iff r _).mpr
        (Or.inr ⟨h2.1,hpair,a,by simp,haL⟩)⟩,hpair.trans hR.symm⟩
  · have hR : localRank r s = 1 := by simp [localRank,h0,h2]
    refine ⟨?_,?_⟩
    · intro t ht htI
      rw [hR]
      rcases (rank_eq_card_iff r t).mp htI.2 with ht'|⟨hr,hT,⟨a,ha,haL⟩⟩
      · exact ht'
      · have hle := Finset.card_le_card ht
        exact False.elim (h2 ⟨hr,by omega,hsimp.mpr ⟨a,ht ha,haL⟩⟩)
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hsub : ({a} : Finset Elem) ⊆ s := by simp [ha]
      exact ⟨{a},hsub,⟨hsub.trans hs,(rank_eq_card_iff r _).mpr (Or.inl (by simp))⟩,by simp [hR]⟩

#print axioms indep_exchange
#print axioms realizes_local_rank
end MatroidPressure
