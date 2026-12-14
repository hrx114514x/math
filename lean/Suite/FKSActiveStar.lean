import Suite.FKSExchange
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An optimum swap across a closed component, including the fact that the
swapped matching is itself optimum, not merely feasible. -/
theorem closed_component_swap (edges : E → Finset V) (h : E → ℝ)
    (s t a b : Finset E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hsa : a.biUnion (blockers edges t) ⊆ b)
    (htb : b.biUnion (blockers edges s) ⊆ a) :
    MaximalWeight edges h ((s \ a) ∪ b) := by
  have H (e f : E) (he : e ∈ s \ a) (hf : f ∈ b) :
      Disjoint (edges e) (edges f) := by
    by_contra hn
    have hbl : e ∈ blockers edges s f :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,fun hd => hn hd.symm⟩
    exact (Finset.mem_sdiff.mp he).2 (htb (Finset.mem_biUnion.mpr ⟨f,hf,hbl⟩))
  have HD : Disjoint (s \ a) b := Finset.disjoint_left.mpr (fun e he hf => by
    obtain ⟨v,hv⟩ := hedge e
    exact Finset.disjoint_left.mp (H e e he hf) hv hv)
  constructor
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact hs.1 e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1 hne
    · exact H e f he hf
    · exact (H f e hf he).symm
    · exact ht.1 e (hb he) f (hb hf) hne
  · intro m hm
    rw [Finset.sum_union HD, ← closed_component_equal_weights edges h s t a b hedge hh hs ht ha hb hsa htb,
      Finset.sum_sdiff ha]
    exact hs.2 m hm

/-- Section 6: a retained weak client of a removed positive pivot needs an
incoming blocker under an optimum exchange. -/
theorem retained_client_incoming_blocker (edges : E → Finset V) (h : E → ℝ)
    (s a b : Finset E) (f e : E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hopt : MaximalWeight edges h ((s \ a) ∪ b))
    (hf : f ∈ a) (hfb : f ∈ blockers edges s e)
    (hfp : 0 < h f) (hweak : 2*loss edges s h e ≤ h f) :
    (blockers edges b e).Nonempty := by
  by_contra! H
  have hsub : blockers edges ((s \ a) ∪ b) e ⊆ (blockers edges s e).erase f := by
    intro g hg
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hg
    rcases Finset.mem_union.mp hm with hm | hm
    · have hh' := Finset.mem_sdiff.mp hm
      exact Finset.mem_erase.mpr ⟨fun eq => hh'.2 (eq.symm ▸ hf),Finset.mem_filter.mpr ⟨hh'.1,hd⟩⟩
    · exact (H ⟨g,Finset.mem_filter.mpr ⟨hm,hd⟩⟩).elim
  have hx := optimum_exchange_bound edges h ((s \ a) ∪ b) {e} hedge hopt
    (by simp [Matching])
  simp only [Finset.sum_singleton,Finset.singleton_biUnion] at hx
  have hh' := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hh g)
  have hsum : (∑ g ∈ (blockers edges s e).erase f, h g) + h f =
      ∑ g ∈ blockers edges s e, h g := by
    rw [add_comm, ← Finset.sum_insert ((show f ∉ (blockers edges s e).erase f by simp)), Finset.insert_erase hfb]
  unfold loss at hweak
  linarith only [hweak,hfp,hx,hh',hsum]

/-- The active two-edge client's leaf has a covering edge in the swapped
component, and it is the sole blocker in the full incoming matching. -/
theorem active_star_cover (edges : E → Finset V) (h : E → ℝ)
    (s t a b : Finset E) (f e : E) (c l : V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (ht : MaximalWeight edges h t) (hb : b ⊆ t)
    (hopt : MaximalWeight edges h ((s \ a) ∪ b))
    (hf : f ∈ a) (hfb : f ∈ blockers edges s e)
    (hfp : 0 < h f) (hweak : 2*loss edges s h e ≤ h f)
    (he : edges e = {c,l}) (hmiss : ∀ g ∈ t, c ∉ edges g) :
    ∃ g ∈ b, l ∈ edges g ∧ blockers edges t e = {g} ∧
      h f/2 ≤ h e ∧ h e ≤ h g ∧
      ∀ r ∈ blockers edges s e, r ≠ f → h r+h f/2 ≤ h e := by
  obtain ⟨g,hg⟩ := retained_client_incoming_blocker edges h s a b f e hedge hh hopt hf hfb hfp hweak
  obtain ⟨hgb,hgmeet⟩ := Finset.mem_filter.mp hg
  have meet (q : E) (hq : q ∈ blockers edges t e) : l ∈ edges q := by
    obtain ⟨hqt,hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨v,hv⟩ := Finset.not_disjoint_iff.mp hn
    have he' : v = c ∨ v = l := by simpa [he] using hv.1
    rcases he' with (rfl | rfl)
    · exact (hmiss q hqt hv.2).elim
    · exact hv.2
  have hgt : g ∈ blockers edges t e := Finset.mem_filter.mpr ⟨hb hgb,hgmeet⟩
  have hl := meet g hgt
  have heq : blockers edges t e = {g} := by
    apply Finset.Subset.antisymm
    · intro p hp
      simp only [Finset.mem_singleton]
      by_contra hn
      exact Finset.disjoint_left.mp
        (ht.1 p (Finset.mem_filter.mp hp).1 g (hb hgb) hn) (meet p hp) hl
    · simpa using hgt
  have hhg := optimum_exchange_bound edges h t {e} hedge ht (by simp [Matching])
  simp [heq] at hhg
  let blockers₀ := blockers edges s e
  have hp : h f ≤ ∑ p ∈ blockers₀, h p := Finset.single_le_sum (fun p _ => hh p) hfb
  change 2*((∑ p ∈ blockers₀, h p)-h e) ≤ h f at hweak
  refine ⟨g,hgb,hl,heq,by linarith only [hp,hweak],hhg,?_⟩
  intro r hr hne
  have hp' : h r ≤ ∑ p ∈ blockers₀.erase f, h p :=
    Finset.single_le_sum (fun p _ => hh p) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsum : (∑ p ∈ blockers₀.erase f, h p)+h f = ∑ p ∈ blockers₀,h p := by
    rw [add_comm, ← Finset.sum_insert ((show f ∉ (blockers edges s e).erase f by simp)),Finset.insert_erase hfb]
  linarith only [hweak,hp',hsum]

#print axioms closed_component_swap
#print axioms retained_client_incoming_blocker
#print axioms active_star_cover

end
end FKS
