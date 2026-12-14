import Suite.FKSSamplingOldArcSurvives

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def SamplingPositiveRejection (ed : E → Finset V) (h : E → ℝ) (a : Finset E) (g : E) : Prop :=
  ∃ f∈blockers ed a g, (∀ j∈blockers ed a g,h j≤h f) ∧ h f/2<loss ed a h g

def SamplingB6PossibleZeroShape (ed : E → Finset V) (h : E → ℝ) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) : Prop :=
  (leftMatchingComponent ed a b C).card=3 ∧ (rightMatchingComponent ed a b C).card=3 ∧
  (actualComponentLinks ed a b C).card=5 ∧
  (∀ j : ↥a ⊕ ↥b,linkComponentMk ed a b j=C  →  (ed (samplingTagLabel j)).card=2) ∧
  (∀ g∈rightMatchingComponent ed a b C, SamplingPositiveRejection ed h a g) ∧
  (∀ f∈leftMatchingComponent ed a b C, SamplingPositiveRejection ed h b f)

def SamplingB6NewMarkClass (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (Bad : Finset E → Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u)) : Prop :=
  C∈actualDirtyComponents ed h τ σ Bad s u ∨
    (3≤(actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ u) C).card ∧
      ¬SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ u) C)

theorem b6_bridge_mark_is_eligible (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (Bad : Finset E → Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u))
    (H : SamplingB6BridgeMarkClass ed h τ σ Bad s u C) :
    SamplingB6NewMarkClass ed h τ σ Bad s u C := by
  rcases H with H|⟨H,j,hj,hR⟩
  · exact Or.inl H
  · refine Or.inr ⟨H,fun HO=>?_⟩
    have h₂ := HO.2.2.2.1 j hj
    omega

/-- Complete cyclic-case mark choice on the uncovered-v₁ event. The
only genuinely all-two six return forces the old first-edge component
dirty; a short single exchange must have a higher-rank incoming edge. -/
theorem actual_B6_cyclic_has_mark (ed : E → Finset V) (x : E → ℝ)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed)
    (h : E → ℝ) (τ σ : ℝ) (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t u : Finset E)
    (D : (groundTwoGraph ed).ConnectedComponent) (v : Fin 7 → D.supp) (hv : Function.Injective v)
    (old : Fin 6 → E) (hOldInj : Function.Injective old)
    (hOld : ∀ i : Fin 6,ed (old i)={(v i.castSucc).val,(v i.succ).val})
    (p : (groundTwoComponent ed D).Walk (v 0) (v 6)) (hTrail : p.IsTrail)
    (hArc : ∀ i : Fin 6,s(v i.castSucc,v i.succ)∈p.edges)
    (hEnd : ¬(groundTwoComponent ed D).IsBridge s(v 5,v 6))
    (hS : 0<P s) (hT : 0<P t) (hU : 0<P u) (hP : Law ed P)
    (hf₁ : old 0∈priceHigh h τ s) (hEven : old 1∈priceHigh h τ t ∧ old 3∈priceHigh h τ t ∧ old 5∈priceHigh h τ t)
    (hOnly : blockers ed (priceHigh h τ t) (old 0)={old 1})
    (hLow : lowInterference ed h τ t (old 0)≤σ*τ)
    (hOrder : h (old 5)≤h (old 0)) (hPrice : 2*h (old 0)<h (old 1))
    (hMiss₁ : pointUncoveredHigh ed h τ (v 1).val u) (hMiss₀ : pointUncoveredHigh ed h τ (v 0).val t)
    (hRanks : ∀ e,2≤(ed e).card)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u (old 1) hEven.1) ∨
    SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u (old 0) hf₁) := by
  classical
  let a := priceHigh h τ t
  let b := priceHigh h τ u
  let a₁ := priceHigh h τ s
  let C := samplingPivotComponent ed h τ t u (old 1) hEven.1
  let C₁ := samplingPivotComponent ed h τ s u (old 0) hf₁
  let e (i : Fin 5) := old i.succ
  let w (i : Fin 7) : V := (v i).val
  have he : Function.Injective e := fun _ _ H=>Fin.succ_injective _ (hOldInj H)
  have hw : Function.Injective w := fun _ _ H=>hv (Subtype.ext H)
  have hHigh := (Finset.mem_filter.mp hf₁).2
  by_cases HD : C∈actualDirtyComponents ed h τ σ Bad t u
  · exact Or.inl (Or.inl HD)
  have hF : old 1∈leftMatchingComponent ed a b C := sampling_pivot_in_own_component ed h τ t u (old 1) hEven.1
  have hAM (S : Finset E) (hSP : 0<P S) : Matching ed (priceHigh h τ S) :=
    fun j hj k hk H=>hP.2.2 S hSP j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 H
  have hDetour (hRank : ∀ q : ↥a ⊕ ↥b, linkComponentMk ed a b q=C  →  (ed (samplingTagLabel q)).card=2) :
      (∃ g∈rightMatchingComponent ed a b C,w 0∈ed g) ∧
      ∀ i : Fin 5, AppearsInSampledComponent ed a b C (e i) :=
    actual_clean_cyclic_opening_retains_old_arc ed x hx hxp hInj h τ σ P Bad t u D v hv old hOldInj
      hOld p hTrail hArc hEnd hT hU hP hEven.1 hHigh hOnly hLow hMiss₁ hh hne hτ hσ hTest HD hRank
  by_cases Hshape : SamplingB6PossibleZeroShape ed h a b C
  · obtain ⟨hl,_,_,hTwo,hReject,_⟩ := Hshape
    obtain ⟨⟨g,hg,hg₀⟩,hAppear⟩ := hDetour hTwo
    have hEven' : e 0∈a ∧ e 2∈a ∧ e 4∈a := hEven
    obtain ⟨hL,hB₃,hB₅⟩ := sampling_cycle_forces_actual_arc_roles ed a b C w e he
      (fun i=>hOld i.succ) hAppear hEven' hMiss₁ (hAM t hT) (hAM u hU) hl
    obtain ⟨hB,hGC⟩ := (mem_rightMatchingComponent ed a b C g).mp hg
    have hgR : (ed g).card=2 := hTwo (.inr ⟨g,hB⟩) hGC
    have hgV := sampled_closing_edge_is_actual_far_end ed a b C w hw
      (old 1) (old 2) (old 3) (old 4) (old 5) g (hOld 1) (hOld 2) (hOld 3) (hOld 4) (hOld 5)
      hL hg hgR hg₀ (hMiss₁ g hB) hB₃ hB₅ (hAM u hU)
    have hgBlock := sampling_unique_blocker_when_endpoint_missing ed a g (old 5)
      (w 6) (w 0) (hgV.trans (Finset.pair_comm _ _)) (hAM t hT) hEven.2.2
      (by simp [show ed (old 5)={w 5,w 6} from hOld 5]) hMiss₀
    obtain ⟨f,hf,_,hR⟩ := hReject g hg
    rw [hgBlock,Finset.mem_singleton] at hf
    rw [hf] at hR
    have H := actual_B6_cyclic_return_dirties_other ed h τ σ P Bad s t u C w hw
      (old 0) (old 1) (old 2) (old 3) (old 4) (old 5) g
      (hOld 0) (hOld 1) (hOld 2) (hOld 3) (hOld 4) (hOld 5) hf₁ hEven.2.2 hL hg hgR hg₀ hB₃ hB₅
      hMiss₁ hMiss₀ (by linarith only [hR]) hOrder hP hT hU hh hne hτ (hσ.trans (by norm_num)) hTest
    exact Or.inr (Or.inl H)
  · by_cases Hbig : 3≤(actualComponentVertices ed a b C).card
    · exact Or.inl (Or.inr ⟨Hbig,Hshape⟩)
    · obtain ⟨g,hg,hgMeet⟩ := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad t u C (old 0) (old 1)
        hh hne hτ hσ hT hU HD hTest hHigh hF hOnly hLow
      obtain ⟨hL,hR⟩ := sampling_two_vertex_sides ed a b C (old 1) g hF hg (lt_of_not_ge Hbig)
      have hgHigh : 3≤(ed g).card := by
        by_contra! HG
        have hG2 : (ed g).card=2 := by have HH:=hRanks g; omega
        have hE2 : (ed (old 1)).card=2 := by
          simp [show ed (old 1)={w 1,w 2} from hOld 1,Finset.card_pair,
            show w 1≠w 2 from fun H=>by have F:=hw H; omega]
        have hAll (q : ↥a ⊕ ↥b) (Hq : linkComponentMk ed a b q=C) : (ed (samplingTagLabel q)).card=2 := by
          cases q with
          | inl q =>
            have H := (mem_leftMatchingComponent ed a b C q.val).mpr ⟨q.property,Hq⟩
            rw [hL,Finset.mem_singleton] at H
            simpa only [samplingTagLabel,Sum.elim_inl,H] using hE2
          | inr q =>
            have H := (mem_rightMatchingComponent ed a b C q.val).mpr ⟨q.property,Hq⟩
            rw [hR,Finset.mem_singleton] at H
            simpa only [samplingTagLabel,Sum.elim_inr,H] using hG2
        have H := (hDetour hAll).2
        have hG₄ : old 3=g := by
          have H₄ := (appears_in_sample_component_sides ed a b C (e 2)).mp (H 2)
          rw [hL,hR,Finset.mem_singleton,Finset.mem_singleton] at H₄
          change old 3=old 1∨old 3=g at H₄
          exact H₄.resolve_left (fun F=>by have G:=hOldInj F; omega)
        have hG₆ : old 5=g := by
          have H₆ := (appears_in_sample_component_sides ed a b C (e 4)).mp (H 4)
          rw [hL,hR,Finset.mem_singleton,Finset.mem_singleton] at H₆
          change old 5=old 1∨old 5=g at H₆
          exact H₆.resolve_left (fun F=>by have G:=hOldInj F; omega)
        have H35 := hOldInj (hG₄.trans hG₆.symm)
        omega
      have hOpen := opened_path_single_cannot_be_clean_single_again ed h τ σ P Bad s t u (old 0) (old 1) g
        hf₁ hEven.1 hPrice hτ (hσ.trans (by norm_num)) hS hT hU hTest hh hne
        (Finset.not_disjoint_iff_nonempty_inter.mp (fun H=>hgMeet H.symm)) HD hL hR
      refine Or.inr ?_
      rcases hOpen.2 with Hdirty|Hnot
      · exact Or.inl Hdirty
      · have hBig : 3≤(actualComponentVertices ed a₁ b C₁).card := by
          by_cases HC : 3≤(actualComponentVertices ed a₁ b C₁).card
          · exact HC
          · exact False.elim (Hnot (sampling_two_vertex_sides ed a₁ b C₁ (old 0) g
              (sampling_pivot_in_own_component ed h τ s u (old 0) hf₁) hOpen.1 (lt_of_not_ge HC)))
        obtain ⟨hGB,hGC⟩ := (mem_rightMatchingComponent ed a₁ b C₁ g).mp hOpen.1
        exact b6_bridge_mark_is_eligible ed h τ σ Bad s u C₁
          (Or.inr ⟨hBig,Sum.inr ⟨g,hGB⟩,hGC,hgHigh⟩)

#print axioms actual_B6_cyclic_has_mark
end
end FKS
