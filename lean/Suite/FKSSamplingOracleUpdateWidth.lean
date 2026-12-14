import Suite.FKSSamplingOraclePriceGrid
import Suite.FKSSamplingOracleClipTraceWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- At a genuine actual reduced-update branch, every normalized price,
threshold, score (including any subset partial score), and clipping
trace uses the indicated bounded grid. -/
theorem sampling_actual_oracle_update_width (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (n : ℕ) (hn : 2≤n) (e₀ : E) (D : ℕ) (hD : 0<D)
    (hL : SamplingListProbability ed L) (hGrid : ∀ a∈L,denominatorGrid D a.1)
    (hY : ∀ e,denominatorGrid D (y e)∧0≤y e∧y e≤1)
    (hγ : denominatorGrid D (samplingGammaRat n))
    (hNext : ¬samplingDeficitMaximum y L (samplingGammaRat n) e₀≤samplingGammaRat n/2) :
    let γ := samplingGammaRat n
    let h (e : E) := samplingDeficitRat y L γ e/samplingDeficitMaximum y L γ e₀
    ∃ P : ℕ,0<P∧P≤2*D ∧
      (∀ e,0≤h e∧h e≤1∧denominatorGrid P (h e)) ∧
      (∀ τ∈samplingRatThresholds h,denominatorGrid P τ∧0≤τ∧τ≤(Fintype.card E+1:ℕ)) ∧
      (∀ m : Finset E,(samplingRatPrice h m).den≤P ∧
        0≤(samplingRatPrice h m).num ∧ (samplingRatPrice h m).num≤(m.card*P:ℕ)) ∧
      ∀ q∈(samplingSortedClipCharged y L).amounts,denominatorGrid D q∧0≤q∧q≤1 := by
  intro γ h
  let δ := samplingDeficitMaximum y L γ e₀
  let p := samplingDeficitRat y L γ
  have hN : 0<γ ∧ γ≤1 := (sampling_rational_update_parameter_bounds n hn).1
  have hPos : 0<δ := (div_pos hN.1 (by norm_num : (0:ℚ)<2)).trans (lt_of_not_ge hNext)
  have hMax : δ≤2 := by
    have H : δ∈Finset.univ.image p := Finset.max'_mem _ _
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp H
    rw [← he]
    unfold p samplingDeficitRat
    apply max_le _ (by norm_num)
    have hM := (actual_sampling_list_marginal_between_zero_one ed L hL.1 hL.2 e).1
    linarith only [(hY e).2.2,hN.2,hM]
  obtain ⟨P,hP,hPB,hPrice⟩ := sampling_actual_normalized_price_grid D hD y L γ e₀
    (fun e=>(hY e).1) hGrid hγ hPos hMax
  have hPG (e : E) : denominatorGrid P (h e) := (hPrice e).2.2
  have hUnit (e : E) : 0≤h e∧h e≤1 := ⟨(hPrice e).1,(hPrice e).2.1⟩
  refine ⟨P,hP,hPB,hPrice,sampling_rat_thresholds_on_grid h P hPG hUnit,
    sampling_price_reduced_width h P hP hPG hUnit,?_⟩
  exact sampling_sorted_clip_charged_width ed y L D hL hGrid (fun e=>⟨(hY e).1,(hY e).2.1⟩)

#print axioms sampling_actual_oracle_update_width
end FKS
