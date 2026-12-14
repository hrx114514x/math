import Suite.FKSSamplingRationalDichotomyNonnegative
import Suite.FKSSamplingActualDyadicStepCapped

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem actual_reduced_rational_sampler_dichotomy_capped (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i, (y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (Bexp : ℕ) (hExp : (1/2:ℚ)^Bexp≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ h : E→ℝ, (∀ e,0≤h e) → ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n) :
    let γ := samplingGammaRat n
    let κ := samplingKappaRat n
    (∀ e, y e+γ/2≤samplingLawListMarginal e L) ∨
      (∃ (M : Finset E) (k : ℕ), k≤Bexp ∧ let R := LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L
        Matching ed M ∧ LeanSuite.SamplingThinning.admissible (Matching ed) R ∧ samplingListMass R=1 ∧
        R.length=L.length+1 ∧
        LeanSuite.SamplingProgress.normSq (actualListDeficit y R γ)≤
          (1-(κ:ℝ)^2/(2*(n:ℝ)^2))*LeanSuite.SamplingProgress.normSq (actualListDeficit y L γ)) := by
  classical
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let deficit (e : E) : ℚ := max (y e+γ-listSampleMarginal e L) 0
  obtain ⟨g,_,HG⟩ := Finset.exists_max_image (Finset.univ : Finset E) deficit ⟨e₀,Finset.mem_univ _⟩
  let D := deficit g
  have hdom₀ (e : E) : deficit e≤D := HG e (Finset.mem_univ _)
  have hdom (e : E) : actualListDeficit y L γ e≤(D:ℝ) := by
    have H : (deficit e:ℝ)≤(D:ℝ) := by exact_mod_cast hdom₀ e
    simpa only [deficit,actualListDeficit,LeanSuite.SamplingProgress.deficit,Rat.cast_max,Rat.cast_sub,Rat.cast_add,Rat.cast_zero] using H
  obtain ⟨⟨hγ,hγ1⟩,⟨hκ,hκ1⟩,hB,hLam⟩ := sampling_rational_update_parameter_bounds n hn
  by_cases hStop : D≤γ/2
  · refine Or.inl (fun e=>?_ )
    have H := (le_max_left (y e+γ-listSampleMarginal e L) 0).trans ((hdom₀ e).trans hStop)
    exact (by linarith only [H] : y e+γ/2≤listSampleMarginal e L)
  · have hD : 0<D := (show 0<γ/2 from by positivity).trans (lt_of_not_ge hStop)
    have hD2 : D≤2 := by
      have hv := (actual_sampling_list_marginal_between_zero_one ed L hL h1 g).1
      apply max_le _ (by norm_num)
      linarith only [(hy g).2,hγ1,hv]
    have hn' : (2:ℚ)≤n := by exact_mod_cast hn
    have hκD : κ*D/(n:ℚ)≤1 := by
      apply (div_le_one (by linarith only [hn'])).mpr
      have H := mul_le_mul hκ1 hD2 hD.le (show (0:ℚ)≤1/4 by norm_num)
      linarith only [H,hn']
    obtain ⟨M,hMList,hM,hGain⟩ := actual_rational_update_oracle_nonnegative_prices ed x y L n hn hnE hY (fun i=>(hy i).1)
      hL h1 hRed hne γ D hγ.le hD g hdom₀ rfl hB hStable
    rw [← hLam] at hGain
    have hExp' : (1/2:ℚ)^Bexp≤κ*D/(n:ℚ) := by
      have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_ge hStop) hκ.le)
        (show (0:ℚ)≤n by positivity)
      have HE : κ*(γ/2)/(n:ℚ)=κ*γ/(2*(n:ℚ)) := by ring
      rw [HE] at H
      exact hExp.trans H
    obtain ⟨k,hkMax,hV,hT,hLen,hC⟩ := actual_sampling_dyadic_contraction_capped ed y L M n (by omega) hnE
      γ κ D hκ hD hκD Bexp hExp' hL h1 hM hdom hGain
    exact Or.inr ⟨M,k,hkMax,hM,hV,hT,hLen,hC⟩

#print axioms actual_reduced_rational_sampler_dichotomy_capped
end
end FKS
