import Suite.FKSSamplingActualFiniteRunNonnegative
import Suite.FKSSamplingActualIterationCapped
import Suite.FKSSamplingRationalDichotomyNonnegativeCapped
import Suite.FKSSamplingDyadicBitCap

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual exact reduced rational iteration with explicit additive
common denominator exponent accounting before exact clipping. -/
theorem actual_reduced_rational_sampler_exact_capped (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (n N : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i, (y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ L,SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n)
    (B : ℕ) (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hCut : Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
      (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2))) :
    ∃ (steps : List (Finset E×ℕ)) (L : List (SamplingAtom E)),
      steps.length≤N ∧ (steps.map Prod.snd).sum≤B*steps.length ∧
      (∀ a ∈ LeanSuite.SamplingThinning.seriesLaw [(1,∅)] steps,
        LeanSuite.SamplingThinning.dyadic (steps.map Prod.snd).sum a.1) ∧
      SamplingListProbability ed L ∧
      (∀ e,samplingLawListMarginal e L=y e) ∧ L.length≤1+N+Fintype.card E ∧
      L=LeanSuite.SamplingThinning.thinMany y (Finset.univ : Finset E).toList
        (LeanSuite.SamplingThinning.seriesLaw [(1,∅)] steps) := by
  classical
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let r := (κ:ℝ)^2/(2*(n:ℝ)^2)
  let c := 1-r
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  obtain ⟨⟨hγ,hγ1⟩,⟨hκ,hκ1⟩,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have hγ0 : 0<(γ:ℝ) := by exact_mod_cast hγ
  have hγ1' : (γ:ℝ)≤1 := by exact_mod_cast hγ1
  have hκ0 : 0<(κ:ℝ) := by exact_mod_cast hκ
  have hκ1' : (κ:ℝ)≤1/4 := by
    have H := (show (κ:ℝ)≤((1/4:ℚ):ℝ) by exact_mod_cast hκ1)
    push_cast at H
    exact H
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hP₀ : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have hA : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,LeanSuite.SamplingThinning.total]
  have hc : 0≤c := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    have HK := pow_le_pow_left₀ hκ0.le hκ1' 2
    have HN := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hn₂ 2
    nlinarith only [HK,HN]
  have hNext (S : List (SamplingAtom E)) (hS : SamplingListProbability ed S) :
      samplingListDominates y S γ∨∃ M k,k≤B ∧ SamplingListGainStep ed y γ c S M k := by
    rcases actual_reduced_rational_sampler_dichotomy_capped ed x y S n hn e₀ hnE hY hy hS.1 hS.2 hRed
      hne B hExp (hStable S hS) with H|⟨M,k,hk,hM,hR,hMass,hLen,hC⟩
    · exact Or.inl H
    · exact Or.inr ⟨M,k,hk,hM,⟨hR,hMass⟩,hC⟩
  obtain ⟨steps,hS,hSum,Rprob,HR⟩ := actual_sampling_list_run_capped ed y γ c hc N B L₀ hP₀ hNext
  let R := LeanSuite.SamplingThinning.seriesLaw L₀ steps
  have hInit : samplingListPotential y L₀ γ≤4*(n:ℝ) := by
    have hdom (i : E) : actualListDeficit y L₀ γ i≤2 := by
      have H : (y i:ℝ)≤1 := by exact_mod_cast (hy i).2
      unfold actualListDeficit LeanSuite.SamplingProgress.deficit
      apply max_le _ (by norm_num)
      have hv0 := (actual_sampling_list_marginal_between_zero_one ed L₀ hP₀.1 hP₀.2 i).1
      have Hv : 0≤(samplingLawListMarginal i L₀:ℝ) := by exact_mod_cast hv0
      linarith only [H,hγ1',Hv]
    have H :=
      LeanSuite.SamplingProgress.normSq_deficit_le (fun i=>(y i:ℝ))
        (fun i=>(samplingLawListMarginal i L₀:ℝ)) γ 2 n (by norm_num) (by exact_mod_cast hnE) hdom
    convert H using 1
    ring
  have hDominates : samplingListDominates y R γ := HR.elim id (fun H=>
    sampling_list_norm_implies_dominance y R γ hγ.le
      (H.trans (sampling_list_contraction_exponential_cutoff c r γ (samplingListPotential y L₀ γ)
        n N rfl hc hγ0 (by omega) hInit hCut)))
  have hT (e : E) (_ : e∈(Finset.univ : Finset E).toList) :
      0≤y e ∧ y e≤samplingLawListMarginal e R := by
    refine ⟨(hy e).1,?_⟩
    have H := hDominates e
    linarith only [H,hγ]
  let seq := (Finset.univ : Finset E).toList
  let L := LeanSuite.SamplingThinning.thinMany y seq R
  have hThin := LeanSuite.SamplingThinning.thinMany_exact y (Matching ed) (sampling_matching_erase ed)
    seq R Rprob.1 hT
  have hDyad (a : SamplingAtom E) (ha : a∈L₀) : LeanSuite.SamplingThinning.dyadic 0 a.1 := by
    have H : a=(1,∅) := List.mem_singleton.mp ha
    rw [H]
    exact ⟨1,by norm_num⟩
  obtain ⟨hLC,hBits⟩ := LeanSuite.SamplingThinning.seriesLaw_size_and_dyadic L₀ 0 hDyad steps
  refine ⟨steps,L,hS,hSum,(by simpa only [L₀,zero_add] using hBits),
    ⟨hThin.1,hThin.2.1.trans Rprob.2⟩,?_,?_,rfl⟩
  · intro e
    simpa only [seq,Finset.mem_toList,Finset.mem_univ,if_true] using hThin.2.2.1 e
  · have HL : L.length≤R.length+Fintype.card E := by
      simpa only [seq,Finset.length_toList,Finset.card_univ] using hThin.2.2.2
    change R.length=1+steps.length at hLC
    omega

#print axioms actual_reduced_rational_sampler_exact_capped
end
end FKS
