import Suite.FKSGroupGainStarActualTerminal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1650000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanCostRow.singleton_pivot_residual
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c) (f : E) (ha : a={f}) :
    K.residual C A T c ≤ 1/3 := by
  classical
  have HC : K.J.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,HI⟩ := K.pivots i hi
    obtain ⟨v,hv,HJ⟩ := K.pivots j hj
    have HE : u=v := Subtype.ext
      ((Finset.mem_singleton.mp (ha ▸ hu)).trans (Finset.mem_singleton.mp (ha ▸ hv)).symm)
    exact Subtype.ext (HI.trans ((congrArg Sum.inl HE).trans HJ.symm))
  have H : (K.J.card:ℝ) ≤ 1 := by exact_mod_cast HC
  unfold GainCleanCostRow.residual
  calc
    _  ≤  ∑ _j∈K.J,(1/3:ℝ) := Finset.sum_le_sum (fun j _=>K.B.gainLiveResidual_unit_third K.keep _ K.cover j)
    _ = (K.J.card:ℝ)/3 := by simp [nsmul_eq_mul,div_eq_mul_inv]
    _  ≤  _ := div_le_div_of_nonneg_right H (by norm_num)

theorem GainCleanComponent.five_star_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hmin : ∀ e,2 ≤ (ed e).card) (f : E) (ha : a={f}) (hb4 : b.card=4)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hFU : T.usable f) (hBU : ∀ e∈b,A.usable e)
    (hWindow : ∀ e∈b,A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    let margin := 3-((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d-gainComponentStaticReserve ed a b)
    (3:ℝ)/20000 ≤ margin := by
  dsimp only
  have HA1 : a.card=1 := by rw [ha]; simp
  have HCenter := C.symm.singleton_center_strict T f ha hReverseUnion hFU
  have HA : (∑ e∈a,T.gainMeanOrdinary e)=0 := by
    rw [ha,Finset.sum_singleton,T.gain_mean_ordinary_strict f HCenter]
  have HQ := Q.actual_single_cover_zero C.symm T A d hs HA1
  have HRes := gain_component_reserve_nonnegative ed a b hmin
  by_cases HW : ∃ e∈b,A.offset e ≤ ℓ*τ
  · obtain ⟨e,he,hE⟩ := HW
    have HK := K.singleton_pivot_residual C A T c f ha
    have H := gain_star_five_nonrejected_margin A b e (K.residual C A T c) hb4 he
      (fun f _=>hmin f) (hBU e he) hE HK
    norm_num at H ⊢
    linarith only [H,HA,HQ,HRes]
  have HR (e : E) (he : e∈b) : (ℓ+20*σ)*τ<A.offset e :=
    lt_of_not_ge (fun H=>hWindow e he ⟨lt_of_not_ge (fun H'=>HW ⟨e,he,H'⟩),H⟩)
  have HK := K.rejected_star_zero C A T c ht f ha hBU HR
  have HB := A.gain_total_ordinary_bound b (fun e _=>hmin e)
  rw [hb4] at HB
  norm_num at HB ⊢
  linarith only [HA,HB,HK,HQ,HRes]

#print axioms GainCleanComponent.five_star_margin
end
end FKS
