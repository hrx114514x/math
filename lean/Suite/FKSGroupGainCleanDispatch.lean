import Suite.FKSGroupGainSmallMarkBridge
import Suite.FKSGroupGainLargeMean
import Suite.FKSGroupGainReserveDecompose

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_actual_clean_nontrivial_dispatch (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (s t : Finset E) (C : highComponentType ed h τ s t)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2≤(ed e).card)
    (h3 : 3≤(actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card)
    (off : highComponentVertex h τ s t → ℝ)
    (hOff : off = fun e=>e.elim (fun f=>T.offset f.1) (fun f=>A.offset f.1))
    (hℓ : ℓ∈samplingToleranceInterval)
    (hNB : ¬samplingSmallBoundary ed h τ σ ℓ s t off C) :
    let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    ∀ (D : GainCleanComponent ed h τ σ s t a b)
      (K : GainCleanCostRow D A T c) (Q : GainCleanCostRow D.symm T A d),
    (∀ e∈a,T.usable e) → (∀ e∈b,A.usable e) →
    let ν := twowayHighNu ed h τ s t C
    let M := ν-((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
       K.residual D A T c+Q.residual D.symm T A d - gainActualComponentReserve ed (priceHigh h τ s) (priceHigh h τ t) C)
    ν/20000≤M ∨ ((SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C ∨
       SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C) ∧ 0≤M) := by
  intro a b D K Q hAU hBU ν M
  have HV := gain_actual_component_size ed (priceHigh h τ s) (priceHigh h τ t) C
  change _=a.card+b.card at HV
  have HL := actualComponentLinks_card ed (priceHigh h τ s) (priceHigh h τ t) C
  change _=(componentLinks ed a b).card at HL
  have hCount := actual_component_graph_card_cases ed (priceHigh h τ s) (priceHigh h τ t) C
  dsimp only at hCount
  rw [HV,HL] at hCount
  have hRes := gain_component_reserve_nonnegative ed a b hmin
  have hReserve := gain_actual_component_reserve_image ed (priceHigh h τ s) (priceHigh h τ t) C
  change _=gainComponentStaticReserve ed a b at hReserve
  let o := (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+K.residual D A T c+Q.residual D.symm T A d
  have hN : ν=2*((componentLinks ed a b).card:ℝ)-((a.card+b.card:ℕ):ℝ) := by
    change 2*((actualComponentLinks ed _ _ C).card:ℝ)-((actualComponentVertices ed _ _ C).card:ℝ)=_
    rw [HV,HL]
  have hM : M=ν-(o-gainComponentStaticReserve ed a b) := by unfold M; rw [hReserve]
  have large (H : a.card+b.card≤(componentLinks ed a b).card ∨
      (a.card+b.card=(componentLinks ed a b).card+1 ∧
        (8≤a.card+b.card ∨ (a.card+b.card=7 ∧ ∃ e∈a∪b,3≤(ed e).card)))) : ν/20000≤M := by
    have L := D.actual_large_mean_margin A T c d K Q hs ht hli hmin H
    change (2*((componentLinks ed a b).card:ℝ)-((a.card+b.card:ℕ):ℝ))/20000 ≤
      2*((componentLinks ed a b).card:ℝ)-((a.card+b.card:ℕ):ℝ)-
        ((∑ e∈b,A.gainMeanOrdinary e)+(∑ e∈a,T.gainMeanOrdinary e)+K.residual D A T c+Q.residual D.symm T A d) at L
    rw [← hN] at L
    rw [hM]
    unfold o
    linarith only [L,hRes]
  rcases hCount with ⟨_,hTree⟩|⟨_,hGraph⟩
  · have hNTree : ν=((a.card+b.card:ℕ):ℝ)-2 := by
      have E : ((a.card+b.card:ℕ):ℝ)=((componentLinks ed a b).card:ℝ)+1 := by exact_mod_cast hTree
      linarith only [hN,E]
    by_cases h8 : 8≤a.card+b.card
    · exact Or.inl (large (Or.inr ⟨hTree,Or.inl h8⟩))
    by_cases h7 : a.card+b.card=7
    · by_cases hR : ∃ e∈a∪b,3≤(ed e).card
      · exact Or.inl (large (Or.inr ⟨hTree,Or.inr ⟨h7,hR⟩⟩))
      have h2 (e : E) (he : e∈a∪b) : (ed e).card=2 := by
        have HA := hmin e
        have HB : ¬3≤(ed e).card := fun H=>hR ⟨e,he,H⟩
        omega
      have ha (e : E) (he : e∈a) := h2 e (Finset.mem_union_left _ he)
      have hb (e : E) (he : e∈b) := h2 e (Finset.mem_union_right _ he)
      have ⟨ha4,hb4⟩ := gain_seven_all_two_side_sizes ed a b
        (matching_subset (D.left.trans (Finset.filter_subset _ _)) hs)
        (matching_subset (D.right.trans (Finset.filter_subset _ _)) ht) h7 (by omega) ha hb
      have H := D.actual_seven_all_two_mean_margin A T c d K Q hs ht hli h7 ha4 hb4 ha hb
      have Hν : ν=5 := by rw [hNTree,h7]; norm_num
      rw [hM,Hν]
      left
      unfold o
      linarith only [hRes,H]
    have h36 : 3 ≤ a.card+b.card ∧ a.card+b.card≤6 := by omega
    have hB (e : highComponentVertex h τ s t) (he : e∈actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C) :
        off e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ) := by
      intro H
      apply hNB
      refine ⟨h3,by omega,?_⟩
      exact ⟨hℓ,⟨e,he,H.1,H.2⟩⟩
    have HA (e : E) (he : e∈a) : T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ) := by
      obtain ⟨he',heC⟩ := (mem_leftMatchingComponent ed _ _ C e).mp he
      have H := hB (Sum.inl ⟨e,he'⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heC⟩)
      simpa only [hOff,Sum.elim_inl] using H
    have HB (e : E) (he : e∈b) : A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ) := by
      obtain ⟨he',heC⟩ := (mem_rightMatchingComponent ed _ _ C e).mp he
      have H := hB (Sum.inr ⟨e,he'⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heC⟩)
      simpa only [hOff,Sum.elim_inr] using H
    obtain ⟨hR,hF⟩ := gain_actual_component_no_isolates_of_usable ed (priceHigh h τ s) (priceHigh h τ t) C
      (fun e he=>let H:=T.pivot_exists e (hAU e he); ⟨H.choose,H.choose_spec.1⟩)
      (fun e he=>let H:=A.pivot_exists e (hBU e he); ⟨H.choose,H.choose_spec.1⟩)
    change a.biUnion (blockers ed (priceHigh h τ t))=b at hR
    change b.biUnion (blockers ed (priceHigh h τ s))=a at hF
    have ha0 : 0<a.card := by
      by_cases E : a=∅
      · have E' : b=∅ := by simpa [E] using hR.symm
        simp [E,E'] at h36
      · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr E)
    have hb0 : 0<b.card := by
      by_cases E : b=∅
      · have E' : a=∅ := by simpa [E] using hF.symm
        simp [E,E'] at h36
      · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr E)
    have HD := D.actual_small_nonboundary_margin A T c d K Q hs ht hli hmin ha0 hb0 h36 hTree hF hR hAU hBU HA HB
    dsimp only at HD
    rw [hM,hNTree]
    rcases HD with H|⟨HC,H⟩
    · exact Or.inl H
    · exact Or.inr ⟨gain_small_mark_shape ed h τ σ ℓ s t C A T D hTree hAU hBU HC,H⟩
  · exact Or.inl (large (Or.inl hGraph))

#print axioms gain_actual_clean_nontrivial_dispatch
end
end FKS
