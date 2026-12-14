import Suite.FKSGroupGainCompleteThreshold
import Suite.FKSGroupGainReducedExactSamplerNonnegative

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem actual_rank_gain_reduced_sampler_closed (ed : E → Finset V)
    (x : E → ℝ) (yPlus : E → ℚ) (n : ℕ) (hn : 5 ≤ n) (e₀ : E) (v₀ : V)
    (hnE : Fintype.card E ≤ n) (hr : ∀ e,2 ≤ (ed e).card∧(ed e).card ≤ n)
    (hx : x∈({x | Feasible ed x} : Set (E→ℝ)).extremePoints ℝ)
    (hxp : ∀ e,0<x e) (hi : Function.Injective ed)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hFeas : Feasible ed x)
    (hPlus : ∀ e,(yPlus e:ℝ)=gainRankOnlyTarget ed (edgeMass ed x) e)
    (hGap : gainResidualCliqueGap ed Finset.univ (edgeMass ed x) (1/10^6)) :
    ∃ (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
      @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=yPlus e := by
  classical
  have hN : 2≤n := by omega
  have hN1 : 1≤n := by omega
  let y := edgeMass ed x
  have hne (e : E) : (ed e).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (hr e).1)
  have hy (e : E) : 0≤y e := by
    unfold y edgeMass discount
    exact mul_nonneg (one_div_nonneg.mpr (rankFactor_pos (hne e).card_pos).le) (hFeas.1 e)
  have hPlusBounds (e : E) : 0≤yPlus e∧yPlus e≤1 := by
    have hR : 0<((ed e).card:ℝ)^3 := by
      exact pow_pos (by exact_mod_cast (hne e).card_pos) 3
    have H : y e≤1-(1/10^6)/((ed e).card:ℝ)^3 := by
      have HH := hGap {e} (Finset.subset_univ _) (by simp)
        e (Finset.mem_singleton_self e) (by simp)
      simpa using HH
    have hω : 0≤(1/10^28:ℝ)/((ed e).card:ℝ)^3 := div_nonneg (by norm_num) hR.le
    have hωc : (1/10^28:ℝ)/((ed e).card:ℝ)^3≤(1/10^6)/((ed e).card:ℝ)^3 :=
      div_le_div_of_nonneg_right (by norm_num) hR.le
    have hLower : (0:ℝ)≤yPlus e := by
      rw [hPlus,gainRankOnlyTarget]
      exact mul_nonneg (by linarith only [hω]) (hy e)
    have hUpper : (yPlus e:ℝ)≤1 := by
      rw [hPlus,gainRankOnlyTarget]
      have J := mul_le_mul_of_nonneg_left H (show 0≤1+(1/10^28:ℝ)/((ed e).card:ℝ)^3 by linarith only [hω])
      exact J.trans (by nlinarith only [hω,hωc,mul_nonneg hω (div_nonneg (by norm_num : (0:ℝ)≤1/10^6) hR.le)])
    exact ⟨by exact_mod_cast hLower,by exact_mod_cast hUpper⟩
  have hSource (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L) :
      Law ed (actualSamplingListLaw (actualListClip yPlus L)) ∧
      ∀ e,marginal (actualSamplingListLaw (actualListClip yPlus L)) e≤gainRankOnlyTarget ed y e := by
    obtain ⟨hV,hMass,hM,_⟩ := actual_list_clip_properties ed L yPlus hL.1 hL.2 (fun e=>(hPlusBounds e).1)
    refine ⟨actual_sampling_list_is_law ed _ hV hMass,?_⟩
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (actualListClip yPlus L):ℝ)≤_
    rw [hM,Rat.cast_min,hPlus]
    exact min_le_left _ _
  have hStable (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L) (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip yPlus L)) n := by
    intro Bad ρ τ hτ hb hTest
    let bad := (Finset.univ : Finset (Finset E)).filter Bad
    have Hbad (m : Finset E) : m∈bad↔Bad m := by simp [bad]
    have HTest : SamplingTests ed h (actualSamplingListLaw (actualListClip yPlus L)) (fun m=>m∈bad) τ (samplingSigma*τ) := by
      refine ⟨?_,?_,?_⟩
      · intro s hs hbs
        exact hTest.insert s hs (fun H=>hbs ((Hbad s).mpr H))
      · intro s t hs ht hbs hbt
        exact hTest.flip s t hs ht (fun H=>hbs ((Hbad s).mpr H)) (fun H=>hbt ((Hbad t).mpr H))
      · intro s t hs ht hbs hbt
        exact hTest.flipInsert s t hs ht (fun H=>hbs ((Hbad s).mpr H)) (fun H=>hbt ((Hbad t).mpr H))
    have HB : (∑ m∈bad,actualSamplingListLaw (actualListClip yPlus L) m)≤ρ := by
      unfold bad
      rw [Finset.sum_filter]
      exact hb
    have HG : gainResidualCliqueGap ed (priceHigh h τ Finset.univ) y (1/10^6) :=
      fun C _=>hGap C (Finset.subset_univ _)
    simpa only [samplingK] using gain_complete_threshold_stability ed h x
      (actualSamplingListLaw (actualListClip yPlus L)) bad τ ρ n v₀ hτ hN1 hnE
      (hSource L hL).1 hh (fun e=>(hr e).1) hx hxp hi hli hFeas (hSource L hL).2 HG HB HTest
  exact actual_rank_gain_reduced_sampler_from_stability_nonnegative_prices ed y yPlus n hn e₀ hnE
    hne (fun e=>⟨(by decide : 1≤2).trans (hr e).1,(hr e).2⟩) hy hPlus hPlusBounds hGap hStable

#print axioms actual_rank_gain_reduced_sampler_closed
end
end FKS
