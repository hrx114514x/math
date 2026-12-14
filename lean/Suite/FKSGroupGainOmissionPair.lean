import Suite.FKSGroupGainOmissionPoint

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainOmittedCount (H : Finset E) (C : Finset E→E→Finset E) (s t : Finset E) : ℕ :=
  ((t∩H).filter (fun e => e∈H\gainCovered H C s)).card

def gainLowPair (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ) (s t : Finset E) : ℝ :=
  ∑ e∈t∩H,gainLowCost ed h H s e/δ

theorem gain_isolated_reverse_cost_le (ed : E→Finset V) (h : E→ℝ) (H s t : Finset E) (δ : ℝ)
    (hδ : 0<δ) (hh : ∀ e,0≤h e) :
    (∑ e∈t∩H,∑ f∈s∩H,if gainIsolatedLink ed H s t e f then gainLowCost ed h H t f/δ else 0)≤
      gainLowPair ed h H δ t s := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro f hf
  by_cases HB : ∃ e∈t∩H,gainIsolatedLink ed H s t e f
  · obtain ⟨e,he,hE⟩ := HB
    have HE (u : E) : gainIsolatedLink ed H s t u f ↔ u=e := by
      constructor
      · intro h
        exact Finset.singleton_inj.mp (h.2.symm.trans hE.2)
      · rintro rfl
        exact hE
    simp_rw [HE]
    simp [he]
  · have HZ : (∑ e∈t∩H,if gainIsolatedLink ed H s t e f then gainLowCost ed h H t f/δ else 0)=0 := by
      apply Finset.sum_eq_zero
      intro e he
      exact if_neg (fun h => HB ⟨e,he,h⟩)
    rw [HZ]
    exact div_nonneg (gainLowCost_nonneg ed h H t f hh) hδ.le

theorem gain_omission_nonexceptional_pair_bound
    (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ ε : ℝ)
    (bad : Finset (Finset E)) (s t : Finset E)
    (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e)
    (hδ : 0<δ) (hε : ε≤δ)
    (hs : Matching ed s) (ht : Matching ed t)
    (hS : ∀ u,Matching ed u→capacityPrice h u≤capacityPrice h s+ε)
    (hT : ∀ u,Matching ed u→capacityPrice h u≤capacityPrice h t+ε)
    (hsGood : s∉bad) (hHigh : ∀ e∈H,ε+6*δ<h e) :
    (gainOmittedCount H (gainDeclaredPartners ed h H δ bad) s t:ℝ)≤
      (gainNonIsolatedLinks ed H s t:ℝ)+gainLowPair ed h H δ s t+gainLowPair ed h H δ t s := by
  classical
  let O := H\gainCovered H (gainDeclaredPartners ed h H δ bad) s
  have HE : (gainOmittedCount H (gainDeclaredPartners ed h H δ bad) s t:ℝ)=
      ∑ e∈t∩H,if e∈O then (1:ℝ) else 0 := by
    unfold gainOmittedCount
    rw [Finset.sum_boole]
  have HS := Finset.sum_le_sum (s:=t∩H) (fun e he =>
    gain_pointwise_omission_charge ed h H δ ε bad s t e hne hh hδ hε hs ht hS hT hsGood he
      (hHigh e (Finset.mem_inter.mp he).2))
  simp only [Finset.sum_add_distrib] at HS
  have HC : (gainNonIsolatedLinks ed H s t:ℝ)=∑ e∈t∩H,(gainBadDegree ed H s t e:ℝ) := by
    unfold gainNonIsolatedLinks gainBadDegree
    rw [Nat.cast_sum]
  have HR := gain_isolated_reverse_cost_le ed h H s t δ hδ hh
  rw [HE,HC]
  apply HS.trans
  exact add_le_add_left HR _

#print axioms gain_omission_nonexceptional_pair_bound
end
end FKS
