import Suite.FKSSamplingAdaptiveStep
import Suite.FKSSamplingExplicitBitCap

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_adaptive_actual_oracle (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n : ℕ) (hn : 2≤n) (e₀ : E) (g : ℚ)
    (GP : 0<g) (H : ¬∀ e,y e≤listSampleMarginal e L)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    ∃ M, samplingAdaptiveSelectedMove ed y L g e₀=some M ∧ Matching ed M ∧
      ((n:ℚ)*g≤samplingLambdaRat n/2 →
        (n:ℚ)*g*samplingDeficitMaximum y L g e₀≤
          samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g) := by
  classical
  let D := samplingDeficitMaximum y L g e₀
  let R := samplingSortedClip y L
  let h (e : E) := samplingDeficitRat y L g e/D
  let S := samplingExecutableOracleMoves ed h R
  let O (e : E) : ℝ := listSampleMarginal e L
  let Y (e : E) : ℝ := y e
  let δ := actualListDeficit y L g
  have hDMax (e : E) : samplingDeficitRat y L g e≤D :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
  have hDmem : D∈Finset.univ.image (samplingDeficitRat y L g) := Finset.max'_mem _ _
  obtain ⟨u,_,Hu⟩ := Finset.mem_image.mp hDmem
  have DB := sampling_adaptive_failure_deficit_gt y L g e₀ H
  have DP : 0<D := GP.trans DB
  have DR : 0<(D:ℝ) := by exact_mod_cast DP
  have hDef (e : E) : ((samplingDeficitRat y L g e):ℝ)=δ e := by
    simp [δ,samplingDeficitRat,actualListDeficit,LeanSuite.SamplingProgress.deficit,Rat.cast_max]
  have hRv (i : E) : (h i:ℝ)=δ i/(D:ℝ) := by simp [h,hDef]
  have hdMax (i : E) : δ i≤(D:ℝ) := by
    rw [← hDef]
    exact_mod_cast hDMax i
  have hh (i : E) : 0≤h i := div_nonneg (le_max_right _ _) DP.le
  have hh1 (i : E) : h i≤1 := (div_le_one DP).mpr (hDMax i)
  have hhG : h u=1 := by unfold h; rw [Hu,div_self DP.ne']
  have hhR (i : E) : (0:ℝ)≤(h i:ℝ) := by exact_mod_cast hh i
  obtain ⟨hV,hMass,hCl,_⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 hy
  have hCL (i : E) : marginal (actualSamplingListLaw R) i=min (Y i) (O i) := by
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal i (samplingSortedClip y L):ℝ)=_
    rw [hCl,Rat.cast_min]
  have hMarg (i : E) : marginal (actualSamplingListLaw R) i≤edgeMass ed x i := by
    rw [hCL,← hY]
    exact min_le_left _ _
  obtain ⟨hS,hMat,hGain⟩ := sampling_executable_pick_progress ed h x R n hn hnE hV hMass
    hh hh1 hne u hhG hMarg hRed (hStable _ hhR)
  change S.Nonempty at hS
  let M := samplingPickBest h S hS
  refine ⟨M,?_,hMat,?_⟩
  · unfold samplingAdaptiveSelectedMove
    change (if q : S.Nonempty then _ else _)=_
    rw [dif_pos hS]
  intro Budget
  let a (i : E) : ℝ := if i∈M then 1 else 0
  change (∑ i,(h i:ℝ)*marginal (actualSamplingListLaw R) i)+samplingLambda n <
    (samplingRatPrice h M:ℝ) at hGain
  have hScore : (samplingRatPrice h M:ℝ)=∑ i,(h i:ℝ)*a i := by
    rw [sampling_rat_price_cast]
    unfold samplingPrice a
    simp only [mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    simp
  rw [hScore] at hGain
  simp_rw [hCL] at hGain
  have hGain' : samplingLambda n<∑ i,(δ i/(D:ℝ))*(a i-min (Y i) (O i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← hRv]
    linarith only [hGain]
  have Budget' : (n:ℝ)*(g:ℝ)≤samplingLambda n/2 := by
    rw [← sampling_lambda_rational_cast]
    exact_mod_cast Budget
  have hG₀ := LeanSuite.SamplingProgress.clipped_price_gain Y O a
    (by exact_mod_cast GP.le : (0:ℝ)≤(g:ℝ)) DR hdMax
    (by exact_mod_cast hnE : (Fintype.card E:ℝ)≤n) Budget'
    (by simpa only [actualListDeficit,δ,Y,O] using hGain')
  have hSlo := sampling_adaptive_slope_cast y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g
  have Inc (i : E) : (samplingAdaptiveIncidence M i:ℝ)=a i := by
    by_cases H : i∈M <;> simp [H,samplingAdaptiveIncidence,a]
  simp_rw [Inc] at hSlo
  have E : (n:ℝ)*(g:ℝ)*(D:ℝ)≤
      (samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g:ℝ) := by
    rw [hSlo]
    exact (mul_le_mul_of_nonneg_right Budget' DR.le).trans hG₀
  exact_mod_cast E

theorem sampling_adaptive_explicit_retry_bound (n : ℕ) (hn : 2≤n) :
    (1/2:ℚ)^(samplingExplicitBitCap n+1)≤(samplingGammaRat n)^2 := by
  have hnQ : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have T := mul_le_mul_of_nonneg_right (sampling_explicit_bit_cap_correct n hn)
    (show 0≤(1/2:ℚ) by norm_num)
  rw [pow_succ]
  refine T.trans_eq ?_
  unfold samplingKappaRat samplingGammaRat
  field_simp [hnQ] <;> ring

#print axioms sampling_adaptive_actual_oracle
#print axioms sampling_adaptive_explicit_retry_bound
end FKS

