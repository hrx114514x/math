import Suite.FKSSamplingB6ReversePath
import Suite.FKSSamplingGroundBridgeLift
import Suite.FKSSamplingMarkProbability

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Given a source six-path in the chosen bridge / cyclic orientation,
the actual third-draw output has a mark with probability one third.
This wraps the genuine bridge and cycle constructions, not merely
the bare uncovered-vertex probability. -/
theorem actual_B6_oriented_mark_probability (ed : E → Finset V) (x : E → ℝ)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed)
    (h : E → ℝ) (τ σ : ℝ) (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t : Finset E)
    (D : (groundTwoGraph ed).ConnectedComponent) (v : Fin 7 → D.supp) (hv : Function.Injective v)
    (old : Fin 6 → E) (hOldInj : Function.Injective old)
    (hOld : ∀ i : Fin 6,ed (old i)={(v i.castSucc).val,(v i.succ).val})
    (p : (groundTwoComponent ed D).Walk (v 0) (v 6)) (hTrail : p.IsTrail)
    (hArc : ∀ i : Fin 6,s(v i.castSucc,v i.succ)∈p.edges)
    (hOrient : (groundTwoComponent ed D).IsBridge s(v 0,v 1) ∨
      (¬(groundTwoComponent ed D).IsBridge s(v 5,v 6))∧ h (old 5) ≤ h (old 0))
    (hS : 0<P s) (hT : 0<P t) (hP : Law ed P)
    (hf₁ : old 0∈priceHigh h τ s) (hEven : old 1∈priceHigh h τ t ∧ old 3∈priceHigh h τ t ∧ old 5∈priceHigh h τ t)
    (hOnly : blockers ed (priceHigh h τ t) (old 0)={old 1})
    (hLow : lowInterference ed h τ t (old 0) ≤ σ*τ) (hPrice : 2*h (old 0)<h (old 1))
    (hMiss₀ : pointUncoveredHigh ed h τ (v 0).val t) (hRanks : ∀ e,2 ≤ (ed e).card)
    (hFeas : Feasible ed x) (hMarg : ∀ e,rankFactor (ed e).card*marginal P e ≤ x e)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    1/3 ≤ sampleBadMass P (fun u=>
      SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u (old 1) hEven.1) ∨
      SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u (old 0) hf₁)) := by
  apply actual_B6_mark_probability_from_opening ed h x τ σ P Bad s t (v 1).val (old 0) (old 1) hf₁ hEven.1
    hFeas hP hRanks hMarg
  intro u hU hMiss₁
  rcases hOrient with hBridge|⟨hEnd,hOrder⟩
  · have hBr := sampling_component_bridge_ambient D (v 0) (v 1) hBridge
    rw [Sym2.eq_swap] at hBr
    have hRank₂ : (ed (old 1)).card=2 := by
      simp [show ed (old 1)={(v 1).val,(v 2).val} from hOld 1,Finset.card_pair,
        show (v 1).val≠(v 2).val from fun H=>by have F:=hv (Subtype.ext H); omega]
    have hV₂ : (v 1).val∈ed (old 1) := by
      rw [show ed (old 1)={(v 1).val,(v 2).val} from hOld 1]
      exact Finset.mem_insert_self _ _
    have hNe : old 0≠old 1 := fun H=>by have F:=hOldInj H; omega
    rcases actual_B6_bridge_has_mark ed h τ σ P Bad s t u (old 0) (old 1) (v 0).val (v 1).val
      (hOld 0) hV₂ hRank₂ hf₁ hEven.1 hNe hOnly hLow hPrice hBr hMiss₁ hRanks hInj hP hS hT hU hh hne hτ hσ hTest with H|H
    · exact Or.inl (b6_bridge_mark_is_eligible ed h τ σ Bad t u _ H)
    · exact Or.inr (b6_bridge_mark_is_eligible ed h τ σ Bad s u _ H)
  · exact actual_B6_cyclic_has_mark ed x hx hxp hInj h τ σ P Bad s t u D v hv old hOldInj hOld
      p hTrail hArc hEnd hS hT hU hP hf₁ hEven hOnly hLow hOrder hPrice hMiss₁ hMiss₀
      hRanks hh hne hτ hσ hTest

#print axioms actual_B6_oriented_mark_probability
end
end FKS
