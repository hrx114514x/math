import Suite.FKSGroupGainActualComponentData
import Suite.FKSSamplingActualMoveList

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_tests_from_global_matching_optimum (ed : E→Finset V) (h : E→ℝ)
    (p : Finset E→ℝ) (Bad : Finset E→Prop) (τ Δ : ℝ) (hp : Law ed p)
    (hMax : ∀ s,0<p s→¬Bad s→∀ U,Matching ed U→samplingPrice h U≤samplingPrice h s+Δ) :
    SamplingTests ed h p Bad τ Δ := by
  have hFlip (s t : Finset E) (hs : 0<p s) (ht : 0<p t)
      (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
      Matching ed (samplingComponentFlip ed h τ s t C) := by
    obtain ⟨hL,hR,_,hF⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ t) C
    exact samplingFlip_is_matching ed h τ s _ _ (hp.2.2 s hs)
      (matching_subset (hR.trans (Finset.filter_subset _ _)) (hp.2.2 t ht)) hF
  refine ⟨?_,?_,?_⟩
  · intro s hs hb U hU hM _
    exact hMax s hs hb _ (gain_insertion_move_matching ed _ _ (hp.2.2 s hs) hM)
  · intro s t hs ht hbs hbt C hC
    exact hMax s hs hbs _ (hFlip s t hs ht C)
  · intro s t hs ht hbs hbt C hC e _
    exact hMax s hs hbs _ (gain_insertion_move_matching ed _ _ (hFlip s t hs ht C) (singleton_sampling_matching ed e))

#print axioms gain_tests_from_global_matching_optimum
end
end FKS
