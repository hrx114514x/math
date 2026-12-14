import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

namespace QuantitativePratt

/-- Edges are allowed to be oriented; no two distinct members of a matching
have a common endpoint. -/
def IsResidueMatching {α : Type*} (m : Finset (α × α)) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem cover_of_matching_bound {α : Type*} [DecidableEq α]
    (E : Finset (α × α)) (k : ℕ)
    (h : ∀ m ⊆ E, IsResidueMatching m → m.card < k) :
    ∃ C : Finset α, C.card ≤ 2 * (k - 1) ∧
      ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  let S := E.powerset.filter IsResidueMatching
  have hn : S.Nonempty := ⟨∅, by simp [S, IsResidueMatching]⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S Finset.card hn
  have hm1 : m ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
  have hm2 : IsResidueMatching m := (Finset.mem_filter.mp hm).2
  let C := m.image Prod.fst ∪ m.image Prod.snd
  refine ⟨C, ?_, ?_⟩
  · have h₁ : (m.image Prod.fst).card ≤ m.card := Finset.card_image_le
    have h₂ : (m.image Prod.snd).card ≤ m.card := Finset.card_image_le
    have h₃ := Finset.card_union_le (m.image Prod.fst) (m.image Prod.snd)
    have h₄ := h m hm1 hm2
    dsimp [C]
    omega
  · intro e he
    by_contra! hh
    have hne : e ∉ m := fun hem => hh.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hem))
    have hother (f : α × α) (hf : f ∈ m) :
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
      have hf1 : f.1 ∈ C := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)
      have hf2 : f.2 ∈ C := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)
      exact ⟨fun heq => hh.1 (heq ▸ hf1), fun heq => hh.1 (heq ▸ hf2),
        fun heq => hh.2 (heq ▸ hf1), fun heq => hh.2 (heq ▸ hf2)⟩
    have hins : insert e m ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hm1), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx0
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact (hxy rfl).elim
        · exact hother y hy0
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · obtain ⟨ha,hb,hc,hd⟩ := hother x hx0
          exact ⟨Ne.symm ha, Ne.symm hc, Ne.symm hb, Ne.symm hd⟩
        · exact hm2 x hx0 y hy0 hxy
    have hle := hmax _ hins
    rw [Finset.card_insert_of_not_mem hne] at hle
    omega

/-- The two families of marks and every internal bad edge can be removed
while retaining at least half the original vertices. -/
theorem keep_half_unmarked_no_edges {α : Type*} [DecidableEq α]
    (V M N : Finset α) (E : Finset (α × α))
    (hM : M.card < (V.card + 7) / 8)
    (hN : N.card < (V.card + 7) / 8)
    (h : ∀ m ⊆ E, IsResidueMatching m → m.card < (V.card + 7) / 8) :
    ∃ U ⊆ V, V.card ≤ 2 * U.card ∧
      (∀ v ∈ U, v ∉ M ∧ v ∉ N) ∧ (∀ e ∈ E, e.1 ∉ U ∨ e.2 ∉ U) := by
  obtain ⟨C,hC,hcover⟩ := cover_of_matching_bound E _ h
  let D := (M ∪ N) ∪ C
  let U := V \ D
  refine ⟨U, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · have h₁ := Finset.card_union_le M N
    have h₂ := Finset.card_union_le (M ∪ N) C
    have h₃ : V.card ≤ U.card + D.card := by
      dsimp [U]
      have h₄ := Finset.card_sdiff_add_card_inter V D
      have h₅ : (V ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      omega
    dsimp [D] at *
    omega
  · intro v hv
    have hneg := (Finset.mem_sdiff.mp hv).2
    exact ⟨fun hm => hneg (Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
           fun hn => hneg (Finset.mem_union_left _ (Finset.mem_union_right _ hn))⟩
  · intro e he
    rcases hcover e he with h1 | h2
    · exact Or.inl (fun hu => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h1))
    · exact Or.inr (fun hu => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h2))

#print axioms keep_half_unmarked_no_edges

#print axioms cover_of_matching_bound
end QuantitativePratt
