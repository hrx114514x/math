import Suite.FKSSamplingDeterministicReducedExact

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- A target grid supplied by the caller is carried intact, except
for the single dyadic product from the actual bounded iteration. -/
theorem sampling_deterministic_reduced_fixed_grid
    (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ) (n N B D : ℕ) (hn : 2≤n) (e₀ : E) (v₀ : V)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i)
    (hy : ∀ i,0≤y i ∧ y i≤1) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (hRank : ∀ e,2≤(ed e).card)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hGrid : ∀ e,denominatorGrid D (y e)) :
    ∀ a∈samplingDeterministicReducedOutput ed y n B N e₀,
      denominatorGrid (2^(B*N)*D) a.1 := by
  classical
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let steps := samplingDeterministicRun ed y n B e₀ N L₀
  let T := seriesLaw L₀ steps
  let C := (steps.map Prod.snd).sum
  have hStable (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
      (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n := by
    let R := samplingSortedClip y L
    obtain ⟨hV,hMass,hM,_⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 (fun e=>(hy e).1)
    have hP := actual_sampling_list_is_law ed R hV hMass
    apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw R) n v₀
      hP (by omega) hnE hx hxp hInj hRank hx.1 _ hh hne
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (samplingSortedClip y L):ℝ) ≤ _
    rw [hM,Rat.cast_min,hY]
    exact min_le_left _ _
  have hL0 : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have H : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,total]
  obtain ⟨hN,hSum,_,_⟩ :=
    sampling_deterministic_run_correct ed x y L₀ n B N hn e₀ hnE hY hy hL0 hRed hne hExp hStable
  have hC : C≤B*N := hSum.trans (Nat.mul_le_mul_left B hN)
  have hDiv : 2^C∣2^(B*N)*D := (pow_dvd_pow 2 hC).trans (Nat.dvd_mul_right _ _)
  have hDyad (a : SamplingAtom E) (ha : a∈L₀) : dyadic 0 a.1 := by
    have H : a=(1,∅) := List.mem_singleton.mp ha
    rw [H]
    exact ⟨1,by norm_num⟩
  have hDy := (seriesLaw_size_and_dyadic L₀ 0 hDyad steps).2
  unfold samplingDeterministicReducedOutput
  apply denominatorGrid_thinMany
  · intro a ha
    have HH : dyadic C a.1 := by simpa only [C,zero_add] using hDy a ha
    exact denominatorGrid_multiple hDiv (denominatorGrid_dyadic HH)
  · intro e _
    exact denominatorGrid_multiple (Nat.dvd_mul_left _ _) (hGrid e)
end

#print axioms sampling_deterministic_reduced_fixed_grid
end FKS
