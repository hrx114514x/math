import Suite.FKSSamplingClosingEdgeGeometry

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem actual_clean_high_pivot_has_incoming (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u)) (f : E)
    (hf : f∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C)
    (hU : 0<P u) (hClean : C∉actualDirtyComponents ed h τ σ Bad s u)
    (hτ : 0<τ) (hσ : σ<1/2) (hh : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    ∃ g∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C,¬Disjoint (ed f) (ed g) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  have hNot : ¬(Bad s∨Bad u∨σ*τ<pollingComponentInterference ed h τ s u C) :=
    fun H=>hClean (Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed a b C,H⟩)
  push_neg at hNot
  rw [sampling_component_interference_sides] at hNot
  have hLow : lowInterference ed h τ u f≤σ*τ := by
    have HL := Finset.single_le_sum (f:=lowInterference ed h τ u)
      (fun e _=>Finset.sum_nonneg (fun i _=>hh i)) hf
    have HR : 0≤∑ e∈rightMatchingComponent ed a b C,lowInterference ed h τ s e :=
      Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun i _=>hh i))
    linarith only [HL,HR,hNot.2.2]
  obtain ⟨hA,_,hClosure,_⟩ := matchingComponent_closures ed a b C
  have hf' : τ≤h f := (Finset.mem_filter.mp (hA hf)).2
  have hIns := hTest.insert u hU hNot.2.1 {f} (by simp) (singleton_sampling_matching ed f)
    (by simpa only [Finset.mem_singleton,forall_eq] using hf')
  obtain ⟨g,hG⟩ := tolerant_low_client_has_high_blocker ed h u f τ σ hτ hσ hne hf' hLow hIns
  exact ⟨g,hClosure (Finset.mem_biUnion.mpr ⟨f,hf,hG⟩),(Finset.mem_filter.mp hG).2⟩

theorem a_matching_of_k_labels_hit_by_g_uses_k_distinct_points (ed : E→Finset V)
    (S : Finset E) (g : E) (hS : Matching ed S)
    (hG : ∀ e∈S,¬Disjoint (ed g) (ed e)) : S.card≤(ed g).card := by
  classical
  by_cases HS : S.Nonempty
  · obtain ⟨e₀,he₀⟩ := HS
    have hx : (ed g).Nonempty := by
      obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (hG e₀ he₀)
      exact ⟨v,(Finset.mem_inter.mp hv).1⟩
    let q (e : E) : V := if H : e∈S then (Finset.not_disjoint_iff_nonempty_inter.mp (hG e H)).choose else hx.choose
    have hQ (e : E) (he : e∈S) : q e∈ed g∩ed e := by
      simp only [q,dif_pos he]
      exact (Finset.not_disjoint_iff_nonempty_inter.mp (hG e he)).choose_spec
    exact Finset.card_le_card_of_injOn q (fun e he=>(Finset.mem_inter.mp (hQ e he)).1)
      (fun e he f hf H=>by
        by_contra hn
        exact (Finset.disjoint_left.mp (hS e he f hf hn)) (Finset.mem_inter.mp (hQ e he)).2
          (H.symm ▸ (Finset.mem_inter.mp (hQ f hf)).2))
  · have H := Finset.not_nonempty_iff_eq_empty.mp HS
    simp [H]

theorem actual_B4_same_rank_or_large_single_partner (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s u : Finset E) (f g : E)
    (hf : f∈priceHigh h τ s) (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u))
    (hC : C=samplingPivotComponent ed h τ s u f hf)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s u)
    (hR : rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C={g})
    (S : Finset E) (hS : Matching ed S) (h3 : S.card=3)
    (hOld : ∀ e∈S,τ≤h e ∧ blockers ed (priceHigh h τ s) e={f} ∧ lowInterference ed h τ s e≤σ*τ)
    (hS₀ : 0<P s) (hU : 0<P u) (hτ : 0<τ) (hσ : σ<1/5)
    (hh : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty) (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    samplingStarSameRank ed h τ σ P Bad s f hf u ∨
      (3≤(ed g).card ∧ (ed g).card≠(ed f).card) := by
  have hfL : f∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C :=
    hC.symm ▸ sampling_pivot_in_own_component ed h τ s u f hf
  have hMeet (e : E) (he : e∈S) : ¬Disjoint (ed g) (ed e) := by
    obtain ⟨j,hj,hD⟩ := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad s u C e f
      hh hne hτ hσ hS₀ hU hClean hTest (hOld e he).1 hfL (hOld e he).2.1 (hOld e he).2.2
    rw [hR,Finset.mem_singleton] at hj
    exact hj ▸ hD
  have hSize := a_matching_of_k_labels_hit_by_g_uses_k_distinct_points ed S g hS hMeet
  rw [h3] at hSize
  by_cases HG : (ed g).card=(ed f).card
  · have ⟨j,hj,hD⟩ := actual_clean_high_pivot_has_incoming ed h τ σ P Bad s u C f hfL hU hClean
      hτ (hσ.trans (by norm_num)) hh hne hTest
    rw [hR,Finset.mem_singleton] at hj
    have HR : samplingPivotOpposite ed h τ s u f hf={g} := by
      unfold samplingPivotOpposite
      rw [← hC]
      exact hR
    exact Or.inl ⟨hU,hC ▸ hClean,g,HR,HG,Finset.not_disjoint_iff_nonempty_inter.mp (hj ▸ hD)⟩
  · exact Or.inr ⟨hSize,HG⟩

#print axioms actual_clean_high_pivot_has_incoming
#print axioms actual_B4_same_rank_or_large_single_partner
end
end FKS
