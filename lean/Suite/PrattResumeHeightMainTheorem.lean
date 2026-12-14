import Suite.PrattResumeHeightAmbientLargeLogs
import Suite.PrattResumeHeightExactBudget
import Suite.PrattResumeCutoffTopCover
import Suite.PrattResumeManuscriptGoodPathRows

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_eventual_growth_inputs (C : ℝ) (hC : 1≤C) (Q₀ : ℕ) :
    ∀ᶠ M : ℕ in atTop,
      let L := Real.log (M:ℝ)
      let T := Real.log L
      17≤M ∧ 1≤L ∧ 4≤T ∧ 1≤Real.log T ∧ C*Real.log T≤T ∧
        2*Q₀≤prattSourceCutoff C T := by
  have hNat : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun M : ℕ => Real.log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNat
  have hT : Tendsto (fun M : ℕ => Real.log (Real.log (M:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hCLog := hT.eventually (pratt_large_cutoff_numeric_eventually C hC)
  have hT4 := hT.eventually (eventually_ge_atTop (max (4:ℝ) (2*Q₀)))
  filter_upwards [eventually_ge_atTop (17:ℕ),hL.eventually (eventually_ge_atTop (1:ℝ)),hCLog,hT4]
    with M hM H_L H_C H_T
  let L := Real.log (M:ℝ)
  let T := Real.log L
  have hT4 : 4≤T := (le_max_left _ _).trans H_T
  have hQ : (2:ℝ)*Q₀≤T := (le_max_right _ _).trans H_T
  have hc := (pratt_source_cutoff_bounds C T hC hT4 H_C.2.1).2.1
  have H : T≤Real.exp (C*T*Real.log T) := by
    have h1 := mul_le_mul_of_nonneg_right hC (show 0≤T by positivity)
    have h2 := mul_le_mul_of_nonneg_left H_C.2.1 (show 0≤C*T by positivity)
    have h3 := Real.add_one_le_exp (C*T*Real.log T)
    linarith only [h1,h2,h3]
  have hQ' : 2*Q₀≤prattSourceCutoff C T := by
    exact_mod_cast hQ.trans (H.trans hc)
  exact ⟨hM,H_L,hT4,H_C.2.1,H_C.2.2.1,hQ'⟩

theorem pratt_manuscript_prime_height_final (D : ℝ) (hD : 0<D) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ M : ℕ in atTop,
      let T := Real.log (Real.log (M:ℝ))
      let Y := prattSourceCutoff C T
      let J := prattSourceDepth C T
      ((cutoffCarmichaelDeepTop Y J M).card:ℝ)≤(M:ℝ)*(94/(Real.log (M:ℝ))^D) ∧
      ((prattFullHeightExceptions M (4*(5*(C+1)+2))).card:ℝ)≤
        (M:ℝ)*(95/(Real.log (M:ℝ))^D) := by
  classical
  obtain ⟨σ,t,δ,Q₀,_,ht,hδ,hQ,Hrows⟩ := pratt_manuscript_good_path_rows
  obtain ⟨C,hC,hParam1,hParam2⟩ := pratt_source_choose_cutoff_constant σ D (δ/2) t
    hD (by positivity) ht
  refine ⟨C,hC,?_⟩
  have hS := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (pratt_discard_sqrt_negligible D)
  filter_upwards [pratt_eventual_growth_inputs C hC Q₀,hS] with M H Hsmall
  dsimp only at H ⊢
  obtain ⟨hM,hL,hT,hTL,hGrow,hYC⟩:=H
  let T := Real.log (Real.log (M:ℝ))
  let Y := prattSourceCutoff C T
  let J := prattSourceDepth C T
  obtain ⟨E,hE,hRow⟩ := Hrows M
  let G := prattCanonicalGood M Q₀ E
  have hG (q : ℕ) (hq : G q) : q.Prime ∧ q≤M := ⟨hq.1,hq.2.1⟩
  have hY4 := (pratt_source_cutoff_bounds C T hC hT hTL).1
  have hc : cutoffCarmichaelDeepTop Y J M ⊆
      prattExceptionalTop M (prattRealExceptionalRoots Y M Q₀ E) G ∪ prattDeepGoodTop Y J M G := by
    refine pratt_literal_cutoff_top_cover Y M J G _ _ (by omega) hG ?_ ?_
    · intro q h1 h2 h3 h4
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,h3,h4⟩
    · intro p hp
      obtain ⟨hI,hp',hJ⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpY,hpM⟩:=Finset.mem_Icc.mp hI
      exact ⟨hp',hpY,hpM,hJ⟩
  have hb := pratt_exact_cutoff_budget σ M Q₀ t δ C D E ht hδ (by omega) hL hC hD
    T rfl hT hTL hGrow hYC hParam1 hParam2 hE (hRow prattCanonicalDyad) hc
  have hFull := pratt_full_height_count_from_truncated M C hC T rfl hT hTL
    (fun p h1 h2 _ => pratt_log_bounds_above_nat_sqrt M p hT (by omega) (by omega) h1)
  refine ⟨hb.1,?_⟩
  calc
    _ ≤ Real.sqrt (M:ℝ)+(cutoffCarmichaelDeepTop Y J M).card := hFull
    _ ≤ (M:ℝ)/(Real.log (M:ℝ))^D +(M:ℝ)*(94/(Real.log (M:ℝ))^D) :=
      add_le_add Hsmall hb.1
    _ = _ := by ring

#print axioms pratt_manuscript_prime_height_final
end
end Pratt
