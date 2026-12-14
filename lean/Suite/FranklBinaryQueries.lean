import Suite.FranklBinary

namespace FranklBinary
open Finset
open scoped BigOperators Classical

variable {V : Type*} [DecidableEq V]

def allProfiles (S : Finset V) (Q : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  S.powerset.image (fun X => Q.filter (fun e => e ⊆ X))

theorem selected_profile_count (S H : Finset V) (E : V → Finset V) (Q : Finset (Finset V))
    (inQueries : ∀ i ∈ H, E i ∈ Q) :
    (profiles S H E).card ≤ (allProfiles S Q).card := by
  apply le_trans _ (Finset.card_image_le (f := fun A : Finset (Finset V) =>
    H.filter (fun i => E i ∈ A)))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨Q.filter (fun e => e ⊆ X),mem_image.mpr ⟨X,hX,rfl⟩,?_⟩
  ext i
  simp only [mem_filter,profile]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inQueries i h.1,h.2⟩⟩

/-- Binary threshold-query formulation with arbitrary correctly headed representatives. -/
theorem sdr_binary_for_queries (S H : Finset V) (E : V → Finset V)
    (Q : Finset (Finset V)) (head : ∀ i ∈ H, i ∈ E i)
    (supports : ∀ e ∈ Q, e ⊆ S) (inQueries : ∀ i ∈ H, E i ∈ Q) :
    Real.log 2 * total H E ≤ Real.log (allProfiles S Q).card := by
  have h := sdr_binary_log S H E head (fun i hi => supports _ (inQueries i hi))
  apply h.trans (Real.log_le_log _ (by exact_mod_cast selected_profile_count S H E Q inQueries))
  have hne : (profiles S H E).Nonempty :=
    ⟨profile H E ∅,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩
  exact_mod_cast (card_pos.mpr hne)

def present (S : Finset V) (Q : Finset (Finset V)) : Finset V :=
  S.filter (fun i => ∃ e ∈ Q, i ∈ e)

theorem exists_shortest (Q : Finset (Finset V)) (i : V) (h : ∃ e ∈ Q, i ∈ e) :
    ∃ e ∈ Q, i ∈ e ∧ ∀ a ∈ Q, i ∈ a → e.card ≤ a.card := by
  let Q' := Q.filter (fun e => i ∈ e)
  obtain ⟨e,he,hie⟩ := h
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image Q' Finset.card
    ⟨e,mem_filter.mpr ⟨he,hie⟩⟩
  exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,
    fun b hb hib => hm b (mem_filter.mpr ⟨hb,hib⟩)⟩

noncomputable def chosen (Q : Finset (Finset V)) (i : V) : Finset V :=
  if h : ∃ e ∈ Q, i ∈ e then Classical.choose (exists_shortest Q i h) else ∅

theorem chosen_spec (Q : Finset (Finset V)) (i : V) (h : ∃ e ∈ Q, i ∈ e) :
    chosen Q i ∈ Q ∧ i ∈ chosen Q i ∧
      ∀ e ∈ Q, i ∈ e → (chosen Q i).card ≤ e.card := by
  rw [chosen, dif_pos h]
  exact Classical.choose_spec (exists_shortest Q i h)

theorem chosen_max_visibility (Q : Finset (Finset V)) (i : V) {e : Finset V} (he : e ∈ Q)
    (hi : i ∈ e) : weight e ≤ weight (chosen Q i) := by
  have h := (chosen_spec Q i ⟨e,he,hi⟩).2.2 e he hi
  unfold weight
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (a := (1:ℝ)/2)
    (by norm_num) (by norm_num) h) (by norm_num)

/-- Full binary instance of the threshold theorem. At each present coordinate i,
the representative chosen is most visible (shortest query containing i);
`weight` is its exact visibility, and absent coordinates contribute zero. -/
theorem binary_threshold_harmonic (S : Finset V) (Q : Finset (Finset V))
    (hs : ∀ e ∈ Q, e ⊆ S) :
    Real.log 2 * total (present S Q) (chosen Q) ≤ Real.log (allProfiles S Q).card := by
  exact sdr_binary_for_queries S (present S Q) (chosen Q) Q
    (fun i hi => (chosen_spec Q i (mem_filter.mp hi).2).2.1) hs
    (fun i hi => (chosen_spec Q i (mem_filter.mp hi).2).1)

end FranklBinary

#print axioms FranklBinary.binary_threshold_harmonic
