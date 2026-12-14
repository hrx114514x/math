import Suite.FKSSamplingLinkWedge
import Suite.FKSSamplingMarkedPartner

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def orderedLowBudget (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) : ℝ :=
  ∑ e∈priceHigh h τ s,lowInterference ed h τ t e/τ

def markedBadBudget (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (s t : Finset E) : ℝ :=
  nontrivialLinkCount ed (priceHigh h τ s) (priceHigh h τ t)+
    (orderedLowBudget ed h τ s t+orderedLowBudget ed h τ t s)/σ

theorem low_budget_nonneg (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E)
    (hτ : 0<τ) (hH : ∀ e,0≤h e) : 0≤orderedLowBudget ed h τ s t := by
  unfold orderedLowBudget lowInterference
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (Finset.sum_nonneg (fun e _ =>hH e)) hτ.le)

theorem marked_bad_budget_nonneg (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (s t : Finset E)
    (hτ : 0<τ) (hσ : 0<σ) (hH : ∀ e,0≤h e) :
    0≤markedBadBudget ed h τ σ s t := by
  unfold markedBadBudget
  exact add_nonneg (Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _))
    (div_nonneg (add_nonneg (low_budget_nonneg ed h τ s t hτ hH)
      (low_budget_nonneg ed h τ t s hτ hH)) hσ.le)

/-- Every actual third-party outcome for a marked high edge is either a
feasible (good) single partner or supplies a charged link/low event. -/
theorem marked_pair_alternative (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s t : Finset E) (e : E) (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ<1/2)
    (hH : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (he : e∈priceHigh h τ s)
    (hTest : (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+σ*τ) :
    (∃ f∈priceHigh h τ t,acceptableSinglePartner ed h τ σ s e f) ∨
      1≤markedBadBudget ed h τ σ s t := by
  classical
  by_cases H : 1≤markedBadBudget ed h τ σ s t
  · exact Or.inr H
  refine Or.inl ?_
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  have hL : 0≤nontrivialLinkCount ed a b := Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hS := low_budget_nonneg ed h τ s t hτ hH
  have hT := low_budget_nonneg ed h τ t s hτ hH
  have hS' : orderedLowBudget ed h τ s t≤σ := by
    have H' : (orderedLowBudget ed h τ s t+orderedLowBudget ed h τ t s)/σ<1 := by
      have HH : markedBadBudget ed h τ σ s t<1 := lt_of_not_ge H
      change nontrivialLinkCount ed a b+
        (orderedLowBudget ed h τ s t+orderedLowBudget ed h τ t s)/σ<1 at HH
      linarith only [HH,hL]
    have hS := (div_lt_iff₀ hσ).mp H'
    linarith only [hS,hT]
  have hT' : orderedLowBudget ed h τ t s≤σ := by
    have H' : (orderedLowBudget ed h τ s t+orderedLowBudget ed h τ t s)/σ<1 := by
      have HH : markedBadBudget ed h τ σ s t<1 := lt_of_not_ge H
      change nontrivialLinkCount ed a b+
        (orderedLowBudget ed h τ s t+orderedLowBudget ed h τ t s)/σ<1 at HH
      linarith only [HH,hL]
    have hT := (div_lt_iff₀ hσ).mp H'
    linarith only [hT,hS]
  have hLocal (s t : Finset E) (i : E) (hi : i∈priceHigh h τ s)
      (hB : orderedLowBudget ed h τ s t≤σ) :
      lowInterference ed h τ t i≤σ*τ := by
    apply (div_le_iff₀ hτ).mp
    refine le_trans (Finset.single_le_sum (f:=fun q =>lowInterference ed h τ t q/τ) (fun q _=> ?_) hi) hB
    unfold lowInterference
    exact div_nonneg (Finset.sum_nonneg (fun j _=>hH j)) hτ.le
  have heL := hLocal s t e he hS'
  have heH := (Finset.mem_filter.mp he).2
  obtain ⟨f,hF⟩ := tolerant_low_client_has_high_blocker ed h t e τ σ hτ hσ' hne heH heL hTest
  obtain ⟨hf,hMeet⟩ := Finset.mem_filter.mp hF
  have hPrice := (Finset.mem_filter.mp hf).2
  have hSingle := selected_link_classification ed a b e f he hf hMeet
  rcases hSingle with hs|hN
  · refine ⟨f,hf,hPrice,hs.1,hLocal t s f hf hT',?_⟩
    have Hloss := weight_blockers_high_low ed h τ t e
    unfold loss at Hloss
    rw [hs.2,Finset.sum_singleton] at Hloss
    have hIns := approximate_insertion_loss_bound ed h t {e} hne (σ*τ) hTest
    simp only [Finset.sum_singleton,Finset.singleton_biUnion] at hIns
    linarith only [Hloss,hIns,heL]
  · exfalso
    exact H (le_trans hN (le_add_of_nonneg_right (div_nonneg (add_nonneg hS hT) hσ.le)))

#print axioms marked_pair_alternative
end
end FKS
