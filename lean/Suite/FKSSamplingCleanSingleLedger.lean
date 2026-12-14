import Suite.FKSGroupGainStarActualTerminal
import Suite.FKSGroupGainCleanSingleCost
import Suite.FKSSamplingComponentMarkStats

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem gain_clean_single_exact_live_one_side
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c)
    (hActA : A.active=priceHigh h τ Finset.univ) (hActT : T.active=priceHigh h τ Finset.univ)
    (f g : E) (hL : a={f}) (hR : b={g}) (hMeet : (ed f∩ed g).Nonempty) :
    (∑ e∈b,A.gainMeanOrdinary e)=0 ∧ K.residual C A T c=0 := by
  classical
  have hf : f∈a := by rw [hL]; simp
  have hg : g∈b := by rw [hR]; simp
  have hfS := C.left hf
  have hgT := C.right hg
  let F : GainHighLabelType h τ := ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hfS).2⟩⟩
  let G : GainHighLabelType h τ := ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hgT).2⟩⟩
  have hfA : f∈A.active := hActA.symm ▸ F.property
  have hfT : f∈T.active := hActT.symm ▸ F.property
  have hgA : g∈A.active := hActA.symm ▸ G.property
  have hBg : blockers ed (priceHigh h τ s) g={f} := by
    have HH := C.forwardClosed
    rw [hR,Finset.singleton_biUnion,hL] at HH
    exact HH.antisymm (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
      ⟨hfS,Finset.not_disjoint_iff_nonempty_inter.mpr (by simpa [Finset.inter_comm] using hMeet)⟩))
  have hBf : blockers ed (priceHigh h τ t) f={g} := by
    have HH := C.backwardClosed
    rw [hL,Finset.singleton_biUnion,hR] at HH
    exact HH.antisymm (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨hgT,Finset.not_disjoint_iff_nonempty_inter.mpr hMeet⟩))
  have hClean := C.clean
  rw [hL,hR,Finset.sum_singleton,Finset.sum_singleton] at hClean
  have hF0 : 0 ≤ lowInterference ed h τ t f := Finset.sum_nonneg (fun e _=>A.price_nonneg e)
  have hG0 : 0 ≤ lowInterference ed h τ s g := Finset.sum_nonneg (fun e _=>A.price_nonneg e)
  have hF := (show lowInterference ed h τ t f  ≤  σ*τ from by linarith only [hClean,hG0])
  have hG := (show lowInterference ed h τ s g  ≤  σ*τ from by linarith only [hClean,hF0])
  have hStrict := (A.gain_clean_single_one_side T g f hfT hfA hBf hBg hF hG hgA).2
  have hInactive := (gain_clean_single_actual_one_side A T G F c (Finset.mem_filter.mp hgT).1 hgA
    hfT hfA hBf hBg hF hG K.B).2
  refine ⟨by rw [hR,Finset.sum_singleton,A.gain_mean_ordinary_strict g hStrict],?_⟩
  unfold GainCleanCostRow.residual
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨f',hf',Hj⟩ := K.pivots j hj
  have HF : f'.val=f := Finset.mem_singleton.mp (hL ▸ hf')
  have HF' : f'=F := Subtype.ext HF
  have H' : ¬K.B.creditData.active (gainHighProject (priceHigh h τ Finset.univ) t) j.val := by
    rw [Hj,HF']
    exact hInactive
  unfold RetainedStarCatalogue.gainLiveResidual
  rw [if_neg H']

theorem gain_clean_single_J_component_reserve
    (ed : E → Finset V) (a b : Finset E) (f g : E)
    (hL : a={f}) (hR : b={g}) (hMeet : (ed f∩ed g).Nonempty)
    (hMin : ∀ e,2 ≤ (ed e).card) :
    (if 3 ≤ (ed f).card∧3 ≤ (ed g).card∧(ed f).card≠(ed g).card∧
      ((ed f).card ≤ 4∨(ed g).card ≤ 4) then (1/16:ℝ) else 0)  ≤  gainComponentStaticReserve ed a b := by
  classical
  split_ifs with H
  · obtain ⟨hf,hg,hNE,hSm⟩ := H
    have hfg : f≠g := fun H=>hNE (H ▸ rfl)
    have hNon : ¬Disjoint (ed f) (ed g) := Finset.not_disjoint_iff_nonempty_inter.mpr hMeet
    have HE : componentLinks ed a b={(f,g)} := by
      ext p
      unfold componentLinks
      constructor
      · intro HP
        obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp HP).1
        rw [hL,Finset.mem_singleton] at h₁
        rw [hR,Finset.mem_singleton] at h₂
        exact Finset.mem_singleton.mpr (Prod.ext h₁ h₂)
      · intro HP
        have HF := Finset.mem_singleton.mp HP
        subst p
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hMeet⟩
        · rw [hL]; simp
        · rw [hR]; simp
    unfold gainComponentStaticReserve gainLinkReserve
    rw [HE,Finset.sum_singleton]
    simp only [Finset.mem_univ,true_and,hfg,hNon,not_false_eq_true,if_true,ne_eq,not_true_eq_false]
    exact (gain_clean_J_reserve hf hg hNE hSm).le
  · exact gain_component_reserve_nonnegative ed a b hMin

theorem gain_clean_single_exact_live_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hActA : A.active=priceHigh h τ Finset.univ) (hActT : T.active=priceHigh h τ Finset.univ)
    (f g : E) (hL : a={f}) (hR : b={g}) (hMeet : (ed f∩ed g).Nonempty)
    (hMin : ∀ e,2 ≤ (ed e).card) :
    (if 3 ≤ (ed f).card∧3 ≤ (ed g).card∧(ed f).card≠(ed g).card∧
      ((ed f).card ≤ 4∨(ed g).card ≤ 4) then (1/16:ℝ) else 0) ≤ 
    -((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)
      +K.residual C A T c+Q.residual C.symm T A d-gainComponentStaticReserve ed a b) := by
  obtain ⟨H₁,H₂⟩ := gain_clean_single_exact_live_one_side C A T c K hActA hActT f g hL hR hMeet
  obtain ⟨H₃,H₄⟩ := gain_clean_single_exact_live_one_side C.symm T A d Q hActT hActA g f hR hL
    (by simpa only [Finset.inter_comm] using hMeet)
  rw [H₁,H₂,H₃,H₄]
  simp only [add_zero,zero_sub,neg_neg]
  exact gain_clean_single_J_component_reserve ed a b f g hL hR hMeet hMin

#print axioms gain_clean_single_exact_live_margin
end
end FKS
