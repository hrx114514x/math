import Suite.FKSSamplingB4MarkClass
import Suite.FKSSamplingActualMarkBudget

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_component_card_side_sum (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) :
    (actualComponentVertices ed a b C).card=(leftMatchingComponent ed a b C).card+
      (rightMatchingComponent ed a b C).card := by
  classical
  symm
  simpa only [samplingAvailableMarkSideLeft,samplingAvailableMarkSideRight,leftMatchingComponent,
    rightMatchingComponent,Finset.mem_singleton,Finset.sum_singleton] using
    (sampling_available_sides_card_eq ed a b {C})

def SamplingB4StructuralShape (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) : Prop :=
  let l := leftMatchingComponent ed a b C
  let r := rightMatchingComponent ed a b C
  (∃ f, l={f} ∧ ((ed f).card=3∨(ed f).card=4) ∧ r.card=3 ∧
    ∀ j∈r,(ed j).card=2 ∧ (ed f∩ed j).Nonempty) ∨
  (∃ f, r={f} ∧ ((ed f).card=3∨(ed f).card=4) ∧ l.card=3 ∧
    ∀ j∈l,(ed j).card=2 ∧ (ed f∩ed j).Nonempty)

def SamplingB4NewMarkClass (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u)) : Prop :=
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  C∈actualDirtyComponents ed h τ σ Bad s u ∨
  (∃ f g, leftMatchingComponent ed a b C={f} ∧ rightMatchingComponent ed a b C={g} ∧
    (3≤(ed f).card∧3≤(ed g).card) ∧
    (ed f).card≠(ed g).card ∧ ((ed f).card≤4∨(ed g).card≤4)) ∨
  (3≤(actualComponentVertices ed a b C).card ∧ ¬SamplingB4StructuralShape ed a b C ∧
    ∃ f∈leftMatchingComponent ed a b C,3≤(ed f).card)

/-- A failing repeat move makes the actual old B4 center markable:
dirty, distinct-rank single link, or a nontrivial component that is
neither a B4 shape nor an all-two B6. Boundary components may have
already been marked and do not need ordering in this local rule. -/
theorem B4_structural_complement_markable (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s u : Finset E)
    (f : E) (hf : f∈priceHigh h τ s) (hRank : (ed f).card=3∨(ed f).card=4)
    (S : Finset E) (hS : Matching ed S) (h3 : S.card=3)
    (hOld : ∀ e∈S,τ≤h e ∧ blockers ed (priceHigh h τ s) e={f} ∧ lowInterference ed h τ s e≤σ*τ)
    (hS₀ : 0<P s) (hU : 0<P u) (hτ : 0<τ) (hσ : σ<1/5)
    (hh : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty) (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (hFail : ¬(samplingStarSameRank ed h τ σ P Bad s f hf u∨
      samplingStarThreeLeaves ed h τ σ P Bad s f hf u)) :
    SamplingB4NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u f hf) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  let C := samplingPivotComponent ed h τ s u f hf
  let L := leftMatchingComponent ed a b C
  let R := rightMatchingComponent ed a b C
  have hF : f∈L := sampling_pivot_in_own_component ed h τ s u f hf
  have hF3 : 3≤(ed f).card := hRank.elim (by omega) (by omega)
  have hF4 : (ed f).card≤4 := hRank.elim (by omega) (by omega)
  by_cases HD : C∈actualDirtyComponents ed h τ σ Bad s u
  · exact Or.inl HD
  obtain ⟨g,hg,_⟩ := actual_clean_high_pivot_has_incoming ed h τ σ P Bad s u C f hF hU HD
    hτ (hσ.trans (by norm_num)) hh hne hTest
  have hV := sampling_component_card_side_sum ed a b C
  change (actualComponentVertices ed a b C).card=L.card+R.card at hV
  by_cases HV : 3≤(actualComponentVertices ed a b C).card
  · refine Or.inr (Or.inr ⟨HV,?_,f,hF,hF3⟩)
    rintro (⟨f',hf',_,hB,hB'⟩|⟨f',hf',_,_,hB'⟩)
    · change L={f'} at hf'
      have H : f=f' := Finset.mem_singleton.mp (hf' ▸ hF)
      subst f'
      exact hFail (Or.inr ⟨hU,HD,hB,hB'⟩)
    · have H := (hB' f hF).1
      omega
  · have HL : 1≤L.card := Finset.card_pos.mpr ⟨f,hF⟩
    have HR : 1≤R.card := Finset.card_pos.mpr ⟨g,hg⟩
    have HL1 : L.card=1 := by omega
    have HR1 : R.card=1 := by omega
    have hL : L={f} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hF)
      (show L.card≤({f}:Finset E).card by rw [HL1,Finset.card_singleton])).symm
    have hgR : g∈R := hg
    have hR : R={g} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hgR)
      (show R.card≤({g}:Finset E).card by rw [HR1,Finset.card_singleton])).symm
    rcases actual_B4_same_rank_or_large_single_partner ed h τ σ P Bad s u f g hf C rfl HD hR
      S hS h3 hOld hS₀ hU hτ hσ hh hne hTest with H|⟨hG,hNE⟩
    · exact (hFail (Or.inl H)).elim
    · exact Or.inr (Or.inl ⟨f,g,hL,hR,⟨hF3,hG⟩,Ne.symm hNE,Or.inl hF4⟩)

#print axioms sampling_component_card_side_sum
#print axioms B4_structural_complement_markable
end
end FKS
