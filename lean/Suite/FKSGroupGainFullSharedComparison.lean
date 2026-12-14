import Suite.FKSGroupGainGoodPair
import Suite.FKSGroupGainBadPair
import Suite.FKSGroupGainSharedRowUpperData
import Suite.FKSSamplingActualOffset
import Suite.FKSSamplingActualMarkMeans

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5100000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Upper and lower estimates refer to the same randomly averaged cost;
all catalogues and covers are selected by the proven lower theorem. -/
theorem gain_full_shared_comparison
    (ed : E→Finset V) (h x y : E→ℝ) (p : Finset E→ℝ) (bad : Finset (Finset E))
    (τ σ ℓ ω ρ : ℝ) (n : ℕ) (v₀ : V)
    (hn : 1≤n) (hsz : Fintype.card E≤n)
    (hp : Law ed p) (hx : Feasible ed x) (hmin : ∀ e,2≤(ed e).card)
    (hi : Function.Injective ed) (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hX : ∀ e∈priceHigh h τ Finset.univ,
      0≤y e ∧ marginal p e≤(1+ω)*y e ∧ edgeMass ed x e=min (y e) (marginal p e))
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ≤1/1000)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hTest : SamplingTests ed h p (fun m=>m∈bad) τ (σ*τ))
    (hℓ : ℓ∈samplingToleranceInterval)
    (hBad : (∑ s∈bad,p s)≤ρ) :
    let H := priceHigh h τ Finset.univ
    let off := samplingActualPairOffset ed h τ σ p (fun m=>m∈bad) hτ hσ hσ' hh hne hTest
    let S := samplingActualMeanMarkStats ed h τ σ ℓ p (fun m=>m∈bad) off
    ∃ cost : ℝ,
      2*gainHighEnergy ed H (marginal p)-120*gainClipD ed H (marginal p) (fun e=>min (y e) (marginal p e))≤cost ∧
      (S.regular+S.dirtyLarge)/20000+S.single/16-2*S.dirty-2*S.boundary-
        100*(n:ℝ)^2*ρ-(2*(26+2/3)/σ)*highLowLoss ed h τ p≤2*gainHighEnergy ed H (marginal p)-cost := by
  classical
  intro H off S
  have hNear (t : Finset E) (ht : 0<p t) (htb : t∉bad) :
      GainLocalInsertBound ed h H t (σ*τ) := by
    intro U hU hC hM
    exact hTest.insert t ht htb U (hC.trans (by decide)) hM (fun e he=>(Finset.mem_filter.mp (hU he)).2)
  let draw (s : Finset E) (hs : 0<p s) (hb : s∉bad) :=
    samplingTolerantDrawFromTests ed h τ σ ℓ p (fun m=>m∈bad) hτ hσ hσ'
      ((by norm_num : (0:ℝ)≤1/100).trans hℓ.1) hℓ.2 hne hh hTest s hs hb
  obtain ⟨choices,row,hChoices,hBadRow,hRow,hLower⟩ :=
    gain_actual_shared_tie_rows ed h x y p bad τ σ ℓ ω v₀ hp hx hmin hi hω0 hω hX hNear draw
  let U (s t : Finset E) := gainUniformMean (choices s) (fun c=>row s c t)
  let R (s t : Finset E) := ∑ c∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
    gainActualComponentReserve ed (priceHigh h τ s) (priceHigh h τ t) c
  let cost := independentMean p (fun s t=>U s t+U t s-R s t)
  refine ⟨cost,?_,?_⟩
  · have HX : gainClipD ed H (marginal p) (edgeMass ed x)=
        gainClipD ed H (marginal p) (fun e=>min (y e) (marginal p e)) := by
      unfold gainClipD
      exact Finset.sum_congr rfl (fun e he=>by rw [(hX e he).2.2])
    unfold cost
    rw [gain_mean_sub,independentMean_iterated,← gain_actual_reserve_expectation,← HX]
    exact hLower
  · let K (s t : Finset E) := samplingActualPairMarkStats ed h τ σ ℓ (fun m=>m∈bad) s t (off s t)
    have hw (e : E) (he : e∈H) :
        0≤edgeMass ed x e ∧ edgeMass ed x e≤marginal p e := by
      rw [(hX e he).2.2]
      refine ⟨le_min (hX e he).1 ?_,min_le_right _ _⟩
      unfold marginal
      exact Finset.sum_nonneg fun m _=>by split <;> simp [hp.1]
    have hcard (s : Finset E) : s.card≤n := (Finset.card_le_univ _).trans hsz
    have hProj (s : Finset E) : ((gainHighProject H s).card:ℝ)≤n := by
      have HC := gain_price_high_sum_projection h τ s (fun _=>(1:ℝ))
      simp at HC
      rw [HC]
      exact_mod_cast (Finset.card_filter_le _ _).trans (hcard s)
    have hRowCap (s t : Finset E) (hs : 0<p s) (hB : s∈bad∨t∈bad) : U s t≤2*(n:ℝ) := by
      apply (gain_uniform_mono (choices s) (G:=fun _=>2*(n:ℝ)) ?_).trans_eq
        (gain_uniform_const (choices s) (hChoices s) _)
      intro c _
      let ed' (e : GainHighLabelType h τ) := ed e.1
      have Hord (Y : GainHighLabelType h τ→Prop) :
          (∑ e∈gainHighProject H t,gainRobustOrdinary ed' Y e)≤(2/3:ℝ)*n := by
        have HX := Finset.sum_le_sum (s:=gainHighProject H t)
          (fun e _=>gain_ordinary_robust_le_two_thirds ed' Y e (hmin e.1))
        simp only [Finset.sum_const,nsmul_eq_mul] at HX
        linarith only [HX,hProj t]
      by_cases hb : s∈bad
      · rw [hBadRow s hs hb c t]
        have HH := Hord (fun _=>False)
        simp only [gainRobustOrdinary,if_false] at HH
        dsimp only [ed',H] at HH ⊢
        have HN : (0:ℝ)≤n := by positivity
        linarith only [HH,HN]
      · have hbt : t∈bad := hB.resolve_left hb
        obtain ⟨cover,_,hcost⟩ := (hRow s hs hb).2 c
        rw [hcost]
        let A := draw s hs hb
        have HR := gain_row_bad_recipient_bound (fun e : GainHighLabelType h τ=>x e.1)
          (gainHighProject H s) v₀ (gain_feasible_high_subtype x H hx) (A.gainHighLabel_partition c)
          (fun e=>hmin e.1) (fun _ _ hh=>Subtype.ext (hi hh))
          (gainHighProject H) (fun t e=>t∉bad ∧ gainLowCost ed h H t e.1≤σ*τ)
          (fun t=>decide (t∈bad)) cover t (by simp [hbt])
        have HO := Hord (fun e=>A.kept c e.1)
        have HN : (0:ℝ)≤n := by positivity
        dsimp only [ed',A,H] at HR HO ⊢
        linarith only [HO,HR,hProj s,HN]
    have hPair (s t : Finset E) (hs : 0<p s) (ht : 0<p t) :
        (U s t+U t s-R s t)+gainSamplingPairMargin (K s t)≤
        gainComponentNuTotal ed H s t+gainRowDeletionEnvelope ed h τ σ p s+
          gainRowDeletionEnvelope ed h τ σ p t+50*(n:ℝ)^2*(if s∈bad∨t∈bad then 1 else 0) := by
      by_cases HB : s∈bad∨t∈bad
      · have Hcap : U s t+U t s≤4*(n:ℝ) := by
          linarith only [hRowCap s t hs HB,hRowCap t s ht HB.symm]
        simpa only [HB,if_true,mul_one] using gain_bad_pair_upper ed h τ σ ℓ p bad s t (off s t)
          n hn (hcard s) (hcard t) hp.1 HB hmin _ Hcap
      · have hbs : s∉bad := fun H=>HB (Or.inl H)
        have hbt : t∉bad := fun H=>HB (Or.inr H)
        let A := draw s hs hbs
        let T := draw t ht hbt
        obtain ⟨CA,FA,E₁,E₂,E₃,E₄⟩ := gain_shared_good_row_data ed h x τ σ ℓ p bad s t hp.1 ht hbt hx hmin hi hw A v₀
          (fun c=>row s c t) (fun c=>let W:=(hRow s hs hbs).2 c; ⟨W.choose,fun e=>W.choose_spec.1 t ht e,W.choose_spec.2 t⟩)
        obtain ⟨CT,FT,F₁,F₂,F₃,F₄⟩ := gain_shared_good_row_data ed h x τ σ ℓ p bad t s hp.1 hs hbs hx hmin hi hw T v₀
          (fun c=>row t c s) (fun c=>let W:=(hRow t ht hbt).2 c; ⟨W.choose,fun e=>W.choose_spec.1 s hs e,W.choose_spec.2 s⟩)
        have hOff : off s t=fun z=>z.elim (fun f=>T.offset f.1) (fun f=>A.offset f.1) :=
          funext (sampling_actual_pair_offset_live ed h τ σ ℓ p (fun m=>m∈bad) hτ hσ hσ' hh hne hTest hℓ s t hs ht hbs hbt)
        have hG := gain_tested_good_pair ed h τ σ ℓ p bad s t A T rfl rfl CA CT
          (fun c=>row s c t) (fun c=>row t c s) FA FT E₁ F₁ E₂ F₂ hTest hs ht
          (hp.2.2 s hs) (hp.2.2 t ht) hi hli hmin E₃ F₃ E₄ F₄ hℓ (off s t) hOff
        unfold U
        rw [(hRow s hs hbs).1,(hRow t ht hbt).1]
        simpa only [HB,if_false,mul_zero,add_zero] using hG
    exact gain_actual_upper_aggregate ed h τ σ p bad ρ n hp hτ hσ hh hBad K _ hPair

#print axioms gain_full_shared_comparison
end
end FKS
