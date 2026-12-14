import Suite.FKSSamplingCycleArcRoles
import Suite.FKSSamplingB6BridgeOffer

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem six_path_tail_pair_ne_first {W : Type*} (v : Fin 7 → W) (hV : Function.Injective v)
    (i : Fin 5) : s(v (i.succ.castSucc),v (i.succ.succ))≠s(v 0,v 1) := by
  intro H
  have hM : v 0∈s(v (i.succ.castSucc),v (i.succ.succ)) :=
    H.symm ▸ Sym2.mem_iff.mpr (Or.inl rfl)
  rcases Sym2.mem_iff.mp hM with H|H
  · have F := congrArg Fin.val (hV H)
    simp at F
  · have F := congrArg Fin.val (hV H)
    simp at F

/-- The cyclic alternative: the actual all-two replacement contains
all five old labels beyond the removed first edge. The witness path
is inside the real high-cut component and can depend on the sample. -/
theorem actual_clean_cyclic_opening_retains_old_arc (ed : E → Finset V) (x : E → ℝ)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed)
    (h : E → ℝ) (τ σ : ℝ) (P : Finset E → ℝ) (Bad : Finset E → Prop) (t u : Finset E)
    (D : (groundTwoGraph ed).ConnectedComponent) (v : Fin 7 → D.supp) (hv : Function.Injective v)
    (old : Fin 6 → E) (hOldInj : Function.Injective old)
    (hOld : ∀ i : Fin 6,ed (old i)={(v i.castSucc).val,(v i.succ).val})
    (p : (groundTwoComponent ed D).Walk (v 0) (v 6)) (hTrail : p.IsTrail)
    (hArc : ∀ i : Fin 6,s(v i.castSucc,v i.succ)∈p.edges)
    (hEnd : ¬(groundTwoComponent ed D).IsBridge s(v 5,v 6))
    (hT : 0<P t) (hU : 0<P u) (hP : Law ed P)
    (hf₂ : old 1∈priceHigh h τ t) (hHigh : τ≤h (old 0))
    (hOnly : blockers ed (priceHigh h τ t) (old 0)={old 1})
    (hLow : lowInterference ed h τ t (old 0)≤σ*τ)
    (hMiss : pointUncoveredHigh ed h τ (v 1).val u)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (hClean : samplingPivotComponent ed h τ t u (old 1) hf₂∉actualDirtyComponents ed h τ σ Bad t u)
    (hRank : ∀ q : ↥(priceHigh h τ t) ⊕ ↥(priceHigh h τ u),
      linkComponentMk ed (priceHigh h τ t) (priceHigh h τ u) q =
        samplingPivotComponent ed h τ t u (old 1) hf₂ → (ed (samplingTagLabel q)).card=2) :
    let C := samplingPivotComponent ed h τ t u (old 1) hf₂
    (∃ g∈rightMatchingComponent ed (priceHigh h τ t) (priceHigh h τ u) C,(v 0).val∈ed g) ∧
    ∀ i : Fin 5,AppearsInSampledComponent ed (priceHigh h τ t) (priceHigh h τ u) C (old i.succ) := by
  classical
  let a := priceHigh h τ t
  let b := priceHigh h τ u
  let C := samplingPivotComponent ed h τ t u (old 1) hf₂
  let R := rightMatchingComponent ed a b C
  let q₂ : ↥a ⊕ ↥b := Sum.inl ⟨old 1,hf₂⟩
  have hR : R⊆b := (matchingComponent_closures ed a b C).2.1
  have h₁ : ed (old 0)={(v 0).val,(v 1).val} := hOld 0
  have h₂ : ed (old 1)={(v 1).val,(v 2).val} := hOld 1
  have hG := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad t u C (old 0) (old 1)
    hh hne hτ hσ hT hU hClean hTest hHigh
    (sampling_pivot_in_own_component ed h τ t u (old 1) hf₂) hOnly hLow
  obtain ⟨g,hg,hgv₀⟩ := opening_path_flip_covers_missing_endpoint ed R (old 0) (v 0).val (v 1).val h₁
    (fun j hj=>hMiss j (hR hj)) hG
  obtain ⟨hgB,hgC⟩ := (mem_rightMatchingComponent ed a b C g).mp hg
  let qg : ↥a ⊕ ↥b := Sum.inr ⟨g,hgB⟩
  refine ⟨⟨g,hg,hgv₀⟩,?_⟩
  have hV₁ : (v 1).val∈ed (old 0) := by simp [h₁]
  have hV₂ : (v 1).val∈ed (old 1) := by simp [h₂]
  have hEa : old 0∉a := by
    intro hMem
    have HD := hP.2.2 t hT (old 0) (Finset.mem_filter.mp hMem).1 (old 1) (Finset.mem_filter.mp hf₂).1
      (fun F=>by have G:=hOldInj F; omega)
    exact (Finset.disjoint_left.mp HD) hV₁ hV₂
  have hEb : old 0∉b := fun H=>hMiss _ H hV₁
  have hEx (q : ↥a ⊕ ↥b) (_ : linkComponentMk ed a b q=C) : samplingTagLabel q≠old 0 := by
    cases q with
    | inl q => exact fun H=>hEa (H ▸ q.property)
    | inr q => exact fun H=>hEb (H ▸ q.property)
  have hAdj : (groundTwoComponent ed D).Adj (v 0) (v 1) :=
    ⟨fun H=>by have F:=hv (Subtype.ext H); omega,old 0,h₁⟩
  intro i
  exact actual_sampled_cycle_keeps_every_old_arc_edge ed x hx hxp hInj a b C D hAdj p hTrail
    (hArc 0) (hArc 5) hEnd (old 0) h₁ hRank hEx qg q₂ hgC rfl hgv₀ hV₂
    _ _ (hArc i.succ) (six_path_tail_pair_ne_first v hv i) (old i.succ) (hOld i.succ)

#print axioms actual_clean_cyclic_opening_retains_old_arc
end
end FKS
