import Suite.FKSSamplingExecutableGainPick
import Suite.FKSSamplingExecutableContraction
import Suite.FKSSamplingActualIteration

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false

section
variable {E : Type} [LinearOrder E] [Fintype E]

def samplingDeficitRat (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) (e : E) : ℚ :=
  max (y e+γ-listSampleMarginal e L) 0

def samplingDeficitMaximum (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) (e₀ : E) : ℚ :=
  (Finset.univ.image (samplingDeficitRat y L γ)).max'
    ((Finset.univ_nonempty_iff.mpr ⟨e₀⟩).image _)

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Executable iteration for the reduced nonadaptive algorithm:
stop at the exact slack threshold, otherwise normalize the exact
deficit, thin the sparse law, select a best actual local move,
and perform the bounded exact rational line search. -/
def samplingDeterministicUpdate (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (n B : ℕ) (e₀ : E) : Option (Finset E×ℕ) :=
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let D := samplingDeficitMaximum y L γ e₀
  if D≤γ/2 then none else
    let R := samplingSortedClip y L
    let h (e : E) := samplingDeficitRat y L γ e / D
    let S := samplingExecutableOracleMoves ed h R
    if H : S.Nonempty then
      some (samplingPickBest h S H,samplingHalvings (κ*D/(n:ℚ)) B)
    else none

theorem sampling_deterministic_update_correct (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n B : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let γ := samplingGammaRat n
    let κ := samplingKappaRat n
    let c := 1-(κ:ℝ)^2/(2*(n:ℝ)^2)
    match samplingDeterministicUpdate ed y L n B e₀ with
    | none => samplingListDominates y L γ
    | some (m,i) => i≤B ∧ SamplingListGainStep ed y γ c L m i := by
  classical
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let D := samplingDeficitMaximum y L γ e₀
  let R := samplingSortedClip y L
  let h (e : E) := samplingDeficitRat y L γ e/D
  let S := samplingExecutableOracleMoves ed h R
  let O (e : E) : ℝ := listSampleMarginal e L
  let Y (e : E) : ℝ := y e
  let d := actualListDeficit y L γ
  have hDMax (e : E) : samplingDeficitRat y L γ e≤D :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
  have hDmem : D∈Finset.univ.image (samplingDeficitRat y L γ) := Finset.max'_mem _ _
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hDmem
  have hDef (e : E) : ((samplingDeficitRat y L γ e):ℝ)=d e := by
    simp [d,samplingDeficitRat,actualListDeficit,LeanSuite.SamplingProgress.deficit,Rat.cast_max]
  obtain ⟨⟨hγ,hγ1⟩,⟨hκ,hκ1⟩,hBudget,hLam⟩ := sampling_rational_update_parameter_bounds n hn
  unfold samplingDeterministicUpdate
  change match (if D≤γ/2 then none else
    if H : S.Nonempty then some (samplingPickBest h S H,samplingHalvings (κ*D/(n:ℚ)) B) else none) with
    | none => samplingListDominates y L γ
    | some (m,i) => i≤B ∧ SamplingListGainStep ed y γ (1-(κ:ℝ)^2/(2*(n:ℝ)^2)) L m i
  by_cases hStop : D≤γ/2
  · rw [if_pos hStop]
    intro e
    have H := (le_max_left (y e+γ-listSampleMarginal e L) 0).trans ((hDMax e).trans hStop)
    linarith only [H]
  · rw [if_neg hStop]
    have hDp : 0<D := (show 0<γ/2 by positivity).trans (lt_of_not_ge hStop)
    have hDR : 0<(D:ℝ) := by exact_mod_cast hDp
    have hD2 : D≤2 := by
      rw [← hg]
      unfold samplingDeficitRat
      have hO := (actual_sampling_list_marginal_between_zero_one ed L hL.1 hL.2 g).1
      exact max_le (by linarith only [(hy g).2,hγ1,hO]) (by norm_num)
    have hR (i : E) : (h i:ℝ)=d i/(D:ℝ) := by simp [h,hDef]
    have hdMax (i : E) : d i≤(D:ℝ) := by
      rw [← hDef]
      exact_mod_cast hDMax i
    have hh (i : E) : 0≤h i := div_nonneg (le_max_right _ _) hDp.le
    have hh1 (i : E) : h i≤1 := (div_le_one hDp).mpr (hDMax i)
    have hhG : h g=1 := by unfold h; rw [hg,div_self hDp.ne']
    have hhR (i : E) : (0:ℝ)≤(h i:ℝ) := by exact_mod_cast hh i
    obtain ⟨hV,hMass,hCl,_⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 (fun i=>(hy i).1)
    have hCL (i : E) : marginal (actualSamplingListLaw R) i=min (Y i) (O i) := by
      rw [actual_sampling_list_law_marginal]
      change (listSampleMarginal i (samplingSortedClip y L):ℝ)=_
      rw [hCl,Rat.cast_min]
    have hMarg (i : E) : marginal (actualSamplingListLaw R) i≤edgeMass ed x i := by
      rw [hCL,← hY]
      exact min_le_left _ _
    obtain ⟨hS,hMat,hGain⟩ := sampling_executable_pick_progress ed h x R n hn hnE hV hMass
      hh hh1 hne g hhG hMarg hRed (hStable _ hhR)
    change S.Nonempty at hS
    rw [dif_pos hS]
    let M := samplingPickBest h S hS
    let a (i : E) : ℝ := if i∈M then 1 else 0
    change (∑ i,(h i:ℝ)*marginal (actualSamplingListLaw R) i)+samplingLambda n
      < (samplingRatPrice h M:ℝ) at hGain
    have hScore : (samplingRatPrice h M:ℝ)=∑ i,(h i:ℝ)*a i := by
      rw [sampling_rat_price_cast]
      unfold samplingPrice a
      simp only [mul_ite,mul_one,mul_zero]
      rw [← Finset.sum_filter]
      simp
    rw [hScore] at hGain
    simp_rw [hCL] at hGain
    have hGain' : samplingLambda n<∑ i,(d i/(D:ℝ))*(a i-min (Y i) (O i)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← hR]
      linarith only [hGain]
    have hG₀ := LeanSuite.SamplingProgress.clipped_price_gain Y O a
      (by exact_mod_cast hγ.le : (0:ℝ)≤(γ:ℝ)) hDR hdMax
      (by exact_mod_cast hnE : (Fintype.card E:ℝ)≤n) hBudget
      (by simpa only [actualListDeficit,d,Y,O] using hGain')
    change (samplingLambda n/2)*(D:ℝ) ≤ ∑ i,d i*(a i-O i) at hG₀
    rw [← hLam] at hG₀
    have hnQ : (2:ℚ)≤n := by exact_mod_cast hn
    have hκD : κ*D/(n:ℚ)≤1 := by
      apply (div_le_one (by linarith only [hnQ])).mpr
      have H := mul_le_mul hκ1 hD2 hDp.le (show (0:ℚ)≤1/4 by norm_num)
      linarith only [H,hnQ]
    have hExp' : (1/2:ℚ)^B≤κ*D/(n:ℚ) := by
      have HH := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_ge hStop) hκ.le)
        (show (0:ℚ)≤n by positivity)
      have HF : κ*(γ/2)/(n:ℚ)=κ*γ/(2*(n:ℚ)) := by ring
      rw [HF] at HH
      exact hExp.trans HH
    obtain ⟨hI,hStepV,hStepMass,_,hDec⟩ :=
      actual_sampling_dyadic_halving_contraction ed y L M n (by omega) hnE γ κ D hκ hDp
        hκD B hExp' hL.1 hL.2 hMat hdMax hG₀
    exact ⟨hI,hMat,⟨hStepV,hStepMass⟩,hDec⟩
end

#print axioms sampling_deterministic_update_correct
end FKS
