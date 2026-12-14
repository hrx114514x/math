import Suite.FKSSamplingDeterministicReducedExact
import Suite.FKSSamplingThinManyTraceWidth

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4200000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_actual_final_reduced_thinning_width
    (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ) (n N B : ℕ) (hn : 2≤n) (e₀ : E) (v₀ : V)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i)
    (hy : ∀ i,0≤y i ∧ y i≤1) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (hRank : ∀ e,2≤(ed e).card)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hCut : Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
      (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2)))
    (D : ℕ) (hGrid : ∀ e,denominatorGrid D (y e)) :
    let L₀ : List (SamplingAtom E) := [(1,∅)]
    let steps := samplingDeterministicRun ed y n B e₀ N L₀
    let R := LeanSuite.SamplingThinning.seriesLaw L₀ steps
    let seq := (Finset.univ : Finset E).sort (·≤·)
    (samplingThinManyCharged y seq R).value=samplingDeterministicReducedOutput ed y n B N e₀ ∧
    ∀ z∈(samplingThinManyCharged y seq R).amounts,
      denominatorGrid (2^(B*N)*D) z ∧ 0≤z ∧ z≤1 := by
  classical
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let r := (κ:ℝ)^2/(2*(n:ℝ)^2)
  let c := 1-r
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let steps := samplingDeterministicRun ed y n B e₀ N L₀
  let R := LeanSuite.SamplingThinning.seriesLaw L₀ steps
  let seq := (Finset.univ : Finset E).sort (·≤·)
  have hStable (Q : List (SamplingAtom E)) (hQ : SamplingListProbability ed Q)
      (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y Q)) n := by
    let T := samplingSortedClip y Q
    obtain ⟨hV,hMass,hM,_⟩ := sampling_sorted_clip_properties ed Q y hQ.1 hQ.2 (fun e=>(hy e).1)
    have hP := actual_sampling_list_is_law ed T hV hMass
    apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw T) n v₀
      hP (by omega) hnE hx hxp hInj hRank hx.1 _ hh hne
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (samplingSortedClip y Q):ℝ) ≤ _
    rw [hM,Rat.cast_min,hY]
    exact min_le_left _ _
  have hP₀ : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have hA : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,LeanSuite.SamplingThinning.total]
  obtain ⟨⟨hγ,hγ1⟩,⟨hκ,hκ1⟩,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have hγ0 : 0<(γ:ℝ) := by exact_mod_cast hγ
  have hγ1' : (γ:ℝ)≤1 := by exact_mod_cast hγ1
  have hκ0 : 0<(κ:ℝ) := by exact_mod_cast hκ
  have hκ1' : (κ:ℝ)≤1/4 := by
    have H := (show (κ:ℝ)≤((1/4:ℚ):ℝ) by exact_mod_cast hκ1)
    push_cast at H
    exact H
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hc : 0≤c := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    have HK := pow_le_pow_left₀ hκ0.le hκ1' 2
    have HN := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hn₂ 2
    nlinarith only [HK,HN]
  have H := sampling_deterministic_run_correct ed x y L₀ n B N hn e₀ hnE hY hy hP₀ hRed hne hExp hStable
  change steps.length≤N ∧ (steps.map Prod.snd).sum≤B*steps.length ∧ SamplingListProbability ed R ∧
      (samplingListDominates y R γ∨samplingListPotential y R γ≤c^N*samplingListPotential y L₀ γ) at H
  obtain ⟨hN,hStep,Rprob,HR⟩ := H
  have hInit : samplingListPotential y L₀ γ≤4*(n:ℝ) := by
    have hdom (i : E) : actualListDeficit y L₀ γ i≤2 := by
      have H : (y i:ℝ)≤1 := by exact_mod_cast (hy i).2
      unfold actualListDeficit LeanSuite.SamplingProgress.deficit
      apply max_le _ (by norm_num)
      have Hv : 0≤(samplingLawListMarginal i L₀:ℝ) :=
        by exact_mod_cast (actual_sampling_list_marginal_between_zero_one ed L₀ hP₀.1 hP₀.2 i).1
      linarith only [H,hγ1',Hv]
    have H := LeanSuite.SamplingProgress.normSq_deficit_le (fun i=>(y i:ℝ))
      (fun i=>(samplingLawListMarginal i L₀:ℝ)) γ 2 n (by norm_num) (by exact_mod_cast hnE) hdom
    convert H using 1
    ring
  have hDom : samplingListDominates y R γ := HR.elim id (fun H=>
    sampling_list_norm_implies_dominance y R γ hγ.le
      (H.trans (sampling_list_contraction_exponential_cutoff c r γ (samplingListPotential y L₀ γ)
        n N rfl hc hγ0 (by omega) hInit hCut)))
  have hT (e : E) (_ : e∈seq) : 0≤y e ∧ y e≤samplingLawListMarginal e R := by
    refine ⟨(hy e).1,?_⟩
    have H := hDom e
    linarith only [H,hγ]
  have hC : (steps.map Prod.snd).sum≤B*N :=
    hStep.trans (Nat.mul_le_mul_left B hN)
  have hDyad (a : SamplingAtom E) (ha : a∈L₀) : dyadic 0 a.1 := by
    have H : a=(1,∅) := List.mem_singleton.mp ha
    rw [H]
    exact ⟨1,by norm_num⟩
  have hDy := (seriesLaw_size_and_dyadic L₀ 0 hDyad steps).2
  have hRGrid (a : SamplingAtom E) (ha : a∈R) :
      denominatorGrid (2^(B*N)*D) a.1 := by
    have HH : dyadic (steps.map Prod.snd).sum a.1 := by simpa only [zero_add] using hDy a ha
    apply denominatorGrid_multiple ((pow_dvd_pow 2 hC).trans (Nat.dvd_mul_right _ _))
    exact denominatorGrid_dyadic HH
  refine ⟨?_,?_⟩
  · exact sampling_thin_many_charged_result y seq R
  · exact sampling_thin_many_charged_width (2^(B*N)*D) y (Matching ed)
      (sampling_matching_erase ed) seq R Rprob.1 Rprob.2.le hRGrid
      (fun e he=>⟨denominatorGrid_multiple (Nat.dvd_mul_left _ _) (hGrid e),(hT e he).1,(hT e he).2⟩)

#print axioms sampling_actual_final_reduced_thinning_width
end FKS
