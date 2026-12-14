import Suite.FKSExchange

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Three pairwise-disjoint tied clients of one positive-weight pivot are
impossible: their simultaneous replacement would improve the matching. -/
theorem tied_clients_card_le_two (edges : E → Finset V) (h : E → ℝ)
    (s i : Finset E) (f : E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s)
    (hi : Matching edges i) (hblock : ∀ e ∈ i, f ∈ blockers edges s e)
    (hf : 0 < h f) (ht : ∀ e ∈ i, 2*loss edges s h e = h f) :
    i.card ≤ 2 := by
  by_contra! H
  have hn : i.Nonempty := Finset.card_pos.mp (by omega)
  have hey := shared_blocker_clients edges h s i f hedge hh hs hi hn hblock
  have Hsum : (∑ e ∈ i, (h f-loss edges s h e)) = (i.card : ℝ)*(h f/2) := by
    calc
      _ = ∑ e ∈ i, h f/2 := Finset.sum_congr rfl (fun e he => by linarith only [ht e he])
      _ = _ := by simp [nsmul_eq_mul]
  rw [Hsum] at hey
  have H' : (2:ℝ) < (i.card : ℝ) := by exact_mod_cast H
  have K := mul_lt_mul_of_pos_right H' (show 0 < h f/2 by linarith)
  linarith only [hey,K]

/-- Group a tied edge by one point of intersection with a shortest
tied edge. Use the empty label for those that miss it. -/
noncomputable def tieGroup (edges : E → Finset V) (e₀ e : E) : Option V :=
  if h : (edges e₀ ∩ edges e).Nonempty then some h.choose else none

theorem tieGroup_some_point (edges : E → Finset V) (e₀ e : E) (v : V)
    (h : tieGroup edges e₀ e = some v) : v ∈ edges e₀ ∩ edges e := by
  unfold tieGroup at h
  split at h
  next H =>
    have he := Option.some.inj h
    rw [← he]
    exact H.choose_spec
  next => simp at h

theorem tieGroup_none_disjoint (edges : E → Finset V) (e₀ e : E)
    (h : tieGroup edges e₀ e = none) : Disjoint (edges e₀) (edges e) := by
  unfold tieGroup at h
  split at h
  next => simp at h
  next H => exact (not_not.mp (fun hn => H (Finset.not_disjoint_iff_nonempty_inter.mp hn)))

/-- All candidate groups are cliques, including the empty label.
The no-three condition is the one proved from the optimal exchange. -/
theorem tieGroup_clique (edges : E → Finset V) (ties : Finset E) (e₀ : E)
    (he₀ : e₀ ∈ ties) (hne : ∀ e ∈ ties, (edges e).Nonempty)
    (h3 : ∀ i ⊆ ties, Matching edges i → i.card ≤ 2)
    (e f : E) (he : e ∈ ties) (hf : f ∈ ties)
    (hg : tieGroup edges e₀ e = tieGroup edges e₀ f) :
    (edges e ∩ edges f).Nonempty := by
  cases H : tieGroup edges e₀ e with
  | some v =>
      have h1 := (Finset.mem_inter.mp (tieGroup_some_point edges e₀ e v H)).2
      have h2 := (Finset.mem_inter.mp (tieGroup_some_point edges e₀ f v (hg.symm.trans H))).2
      exact ⟨v,Finset.mem_inter.mpr ⟨h1,h2⟩⟩
  | none =>
      apply Finset.not_disjoint_iff_nonempty_inter.mp
      intro hd
      have h1 := tieGroup_none_disjoint edges e₀ e H
      have h2 := tieGroup_none_disjoint edges e₀ f (hg.symm.trans H)
      have nde {p q : E} (hp : p ∈ ties) (h : Disjoint (edges p) (edges q)) : p ≠ q := by
        rintro rfl
        obtain ⟨v,hv⟩ := hne p hp
        exact Finset.disjoint_left.mp h hv hv
      have hn01 := nde he₀ h1
      have hn02 := nde he₀ h2
      have hn12 := nde he hd
      let i : Finset E := {e₀,e,f}
      have hi : i ⊆ ties := by intro g hg; simp [i] at hg; rcases hg with rfl|rfl|rfl <;> assumption
      have hm : Matching edges i := by
        intro a ha b hb hneq
        simp [i] at ha hb
        rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
          first | exact (hneq rfl).elim | assumption | apply Disjoint.symm; assumption
      have H' := h3 i hi hm
      simp [i,hn01,hn02,hn12] at H'

def tieChoices (edges : E → Finset V) (e₀ : E) : Finset (Option V) :=
  insert none ((edges e₀).image some)

theorem tieChoices_card (edges : E → Finset V) (e₀ : E) :
    (tieChoices edges e₀).card = (edges e₀).card+1 := by
  rw [tieChoices,Finset.card_insert_of_not_mem (by simp),Finset.card_image_of_injective _ (Option.some_injective V)]

/-- Exact uniform probability for the tie label and the manuscript's
1/(i+1) lower bound from shortest-edge choice. -/
theorem tieGroup_uniform_retention (edges : E → Finset V) (e₀ e : E)
    (hmin : (edges e₀).card ≤ (edges e).card) :
    1/((edges e).card+1:ℝ) ≤ ∑ c ∈ tieChoices edges e₀,
      if tieGroup edges e₀ e = c then 1/((tieChoices edges e₀).card:ℝ) else 0 := by
  have hmem : tieGroup edges e₀ e ∈ tieChoices edges e₀ := by
    cases H : tieGroup edges e₀ e with
    | none => simp [tieChoices]
    | some v => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨v,(Finset.mem_inter.mp (tieGroup_some_point edges e₀ e v H)).1,rfl⟩)
  rw [Finset.sum_eq_single_of_mem (tieGroup edges e₀ e) hmem
    (fun c _ hc => if_neg (Ne.symm hc)),if_pos rfl,tieChoices_card]
  have H : ((edges e₀).card : ℝ) ≤ (edges e).card := by exact_mod_cast hmin
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

#print axioms tied_clients_card_le_two
#print axioms tieGroup_clique
#print axioms tieGroup_uniform_retention
end
end FKS
