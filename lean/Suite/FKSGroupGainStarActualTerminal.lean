import Suite.FKSGroupGainFiveMixedActual
import Suite.FKSGroupGainRejectedStarActual
import Suite.FKSGroupGainDirtyClosed

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

def gainComponentStaticReserve (ed : E → Finset V) (a b : Finset E) : ℝ :=
  ∑ k∈componentLinks ed a b,(99/100)*
    gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1 k.2

theorem gain_component_reserve_nonnegative (ed : E → Finset V) (a b : Finset E)
    (hmin : ∀ e,2 ≤ (ed e).card) : 0 ≤ gainComponentStaticReserve ed a b := by
  unfold gainComponentStaticReserve
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (by norm_num)
  unfold gainLinkReserve
  split
  · exact gainStaticRankReserve_nonneg ((by decide : 1 ≤ 2).trans (hmin _)) ((by decide : 1 ≤ 2).trans (hmin _))
  · exact le_rfl

theorem gain_component_reserve_high_to_two (ed : E → Finset V) (a b : Finset E)
    (hmin : ∀ e,2 ≤ (ed e).card) (e f : E) (hE : (e,f)∈componentLinks ed a b)
    (he : 5 ≤ (ed e).card) (hf : (ed f).card=2) :
    1/21 ≤ gainComponentStaticReserve ed a b := by
  have hne : e≠f := fun H=>by rw [H,hf] at he; omega
  have hD : ¬Disjoint (ed e) (ed f) :=
    Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp hE).2
  have H₁ : (1/21:ℝ) ≤ (99/100)*
      gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) e f := by
    unfold gainLinkReserve
    simp [hne,hD]
    rw [gainStaticRankReserve_symm (ed f).card (ed e).card,hf]
    simpa using (gain_two_high_reserve he).le
  unfold gainComponentStaticReserve
  exact H₁.trans (Finset.single_le_sum (f:=fun k=>(99/100)*
      gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1 k.2)
    (fun k _=>by
      apply mul_nonneg (by norm_num)
      unfold gainLinkReserve
      split
      · exact gainStaticRankReserve_nonneg ((by decide : 1 ≤ 2).trans (hmin _)) ((by decide : 1 ≤ 2).trans (hmin _))
      · exact le_rfl) hE)

theorem TolerantSamplingDraw.gain_total_ordinary_bound
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E)
    (hr : ∀ e∈U,2 ≤ (ed e).card) :
    (∑ e∈U,A.gainMeanOrdinary e) ≤ (2/3)*(U.card:ℝ) := by
  calc
    _  ≤  ∑ _e∈U,(2/3:ℝ) := Finset.sum_le_sum (fun e he=>A.gain_mean_ordinary_bound e (hr e he))
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem TolerantSamplingDraw.gain_one_higher_ordinary_saving
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E)
    (hr : ∀ e∈U,2 ≤ (ed e).card) (e : E) (he : e∈U) (h3 : 3 ≤ (ed e).card) :
    (∑ f∈U,A.gainMeanOrdinary f) ≤ (2/3)*(U.card:ℝ)-1/21 := by
  classical
  have H := A.gain_total_ordinary_bound (U.erase e) (fun f hf=>hr f (Finset.mem_of_mem_erase hf))
  rw [Finset.card_erase_of_mem he,Nat.cast_sub (Finset.card_pos.mpr ⟨e,he⟩),Nat.cast_one] at H
  have HX := Finset.sum_erase_add U A.gainMeanOrdinary he
  have HE := A.gain_ordinary_rank_three e h3
  linarith only [H,HX,HE]

/-- Actual clean four-vertex star: the only zero-margin case retains
exactly the 3/4-rank center and all-three rejected two-edge leaves. -/
theorem GainCleanComponent.four_star_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card) (f : E) (ha : a={f}) (hb3 : b.card=3)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hFU : T.usable f) (hBU : ∀ e∈b,A.usable e)
    (hWindow : ∀ e∈b,A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    let margin := 2-((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d-gainComponentStaticReserve ed a b)
    (2:ℝ)/20000 ≤ margin ∨
      ((ed f).card=3∨(ed f).card=4) ∧ (∀ e∈b,(ed e).card=2 ∧ (ℓ+20*σ)*τ<A.offset e) ∧ 0 ≤ margin := by
  dsimp only
  have HA1 : a.card=1 := by rw [ha]; simp
  have HCenter := C.symm.singleton_center_strict T f ha hReverseUnion hFU
  have HA : (∑ e∈a,T.gainMeanOrdinary e)=0 := by
    rw [ha,Finset.sum_singleton,T.gain_mean_ordinary_strict f HCenter]
  have HQ := Q.actual_single_cover_zero C.symm T A d hs HA1
  have HRes := gain_component_reserve_nonnegative ed a b hmin
  by_cases HW : ∃ e∈b,A.offset e ≤ ℓ*τ
  · obtain ⟨e,he,hE⟩ := HW
    have H := gain_star_four_nonrejected_margin A b e (K.residual C A T c) hb3 he
      (fun f _=>hmin f) (hBU e he) hE (K.actual_triple_fee C A T c ht hli hb3 (fun f _=>hmin f)).1
    exact Or.inl (by norm_num at H ⊢; linarith only [H,HA,HQ,HRes])
  have HR (e : E) (he : e∈b) : (ℓ+20*σ)*τ<A.offset e :=
    lt_of_not_ge (fun H=>hWindow e he ⟨lt_of_not_ge (fun H'=>HW ⟨e,he,H'⟩),H⟩)
  have HK := K.rejected_star_zero C A T c ht f ha hBU HR
  have HB := A.gain_total_ordinary_bound b (fun e _=>hmin e)
  rw [hb3] at HB
  by_cases Hhi : ∃ e∈b,3 ≤ (ed e).card
  · obtain ⟨e,he,H⟩ := Hhi
    have HH := A.gain_one_higher_ordinary_saving b (fun f _=>hmin f) e he H
    rw [hb3] at HH
    exact Or.inl (by norm_num at HH ⊢; linarith only [HH,HA,HK,HQ,HRes])
  have H2 (e : E) (he : e∈b) : (ed e).card=2 := by
    have H1 := hmin e
    by_contra H
    exact Hhi ⟨e,he,by omega⟩
  have Huv : blockers ed (priceHigh h τ t) f=b := by
    rw [ha,Finset.singleton_biUnion] at hReverseUnion
    exact hReverseUnion
  have hF3 := gain_degree_at_most_rank ed (priceHigh h τ t) f
    (matching_subset (Finset.filter_subset _ _) ht)
  rw [Huv,hb3] at hF3
  by_cases hF5 : 5 ≤ (ed f).card
  · obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0<b.card by rw [hb3]; decide)
    have hHit : (f,g)∈componentLinks ed a b := by
      have Hgb : g∈blockers ed (priceHigh h τ t) f := Huv.symm ▸ hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.symm ▸ Finset.mem_singleton_self f,hg⟩,
        Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp Hgb).2⟩
    have HS := gain_component_reserve_high_to_two ed a b hmin f g hHit hF5 (H2 g hg)
    exact Or.inl (by norm_num at HB ⊢; linarith only [HB,HA,HK,HQ,HS])
  exact Or.inr ⟨by omega,fun e he=>⟨H2 e he,HR e he⟩,
    by norm_num at HB ⊢; linarith only [HB,HA,HK,HQ,HRes]⟩

#print axioms GainCleanComponent.four_star_margin
end
end FKS
