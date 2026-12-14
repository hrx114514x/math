import Suite.FKSSamplingAdaptiveRun
import Suite.FKSSamplingExecBasicProof

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveReducedOutput (ed : E→Finset V) (y : E→ℚ) (n : ℕ) (e₀ : E) :
    Option (List (SamplingAtom E)) :=
  (samplingAdaptiveRun ed y n (samplingExplicitBitCap n+1) e₀ (samplingAdaptiveFuel n)
    (1/(8*(n:ℚ))) [(1,∅)]).map
      (thinMany y ((Finset.univ : Finset E).sort (·≤·)))

theorem sampling_adaptive_reduced_output (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ)
    (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    ∃ L, samplingAdaptiveReducedOutput ed y n e₀=some L ∧ SamplingListProbability ed L ∧
      L.length≤1+samplingAdaptiveAcceptCap n+Fintype.card E ∧
      ∀ e,listSampleMarginal e L=y e := by
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let g := 1/(8*(n:ℚ))
  have hL : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have H : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,total]
  have N : (2:ℚ)≤n := by exact_mod_cast hn
  have NP : (0:ℚ)<n := by linarith only [N]
  obtain ⟨_,⟨_,HK⟩,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have O : samplingLambdaRat n≤1 := by unfold samplingKappaRat at HK; linarith only [HK]
  have G : samplingGammaRat n≤g := by
    unfold samplingGammaRat g
    exact div_le_div_of_nonneg_right O (by positivity)
  have G1 : g≤1 := by
    unfold g
    exact (div_le_one (by positivity)).mpr (by linarith only [N])
  have V (e : E) : listSampleMarginal e L₀=0 := by simp [L₀,listSampleMarginal,LeanSuite.SamplingThinning.marginal]
  have P : samplingAdaptivePotential y (fun e=>listSampleMarginal e L₀) g≤4*(n:ℚ) := by
    unfold samplingAdaptivePotential
    calc
      _ ≤ ∑ _ : E,(4:ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        change max (y i+g-listSampleMarginal i L₀) 0 ^ 2≤4
        rw [V]
        have K : max (y i+g-0) 0≤2 := max_le (by linarith only [G1,(hy i).2]) (by norm_num)
        exact (pow_le_pow_left₀ (le_max_right _ _) K 2).trans (by norm_num)
      _ ≤ _ := by
        have H : (Fintype.card E:ℚ)≤n := by exact_mod_cast hnE
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using
          mul_le_mul_of_nonneg_left H (show (0:ℚ)≤4 by norm_num)
  obtain ⟨R,RR,RP,RL,RC⟩ := sampling_adaptive_run_state ed x y n hn e₀ hnE hY
    (fun i=>(hy i).1) hRed hne hStable (samplingAdaptiveFuel n) 0 0 g L₀ hL (by simp [L₀]) G
    (by simpa using G1) (by simpa using P) (by omega)
  let seq := (Finset.univ : Finset E).sort (·≤·)
  let L := thinMany y seq R
  have H := thinMany_exact y (Matching ed) (sampling_matching_erase ed)
    seq R RP.1 (fun e _=>⟨(hy e).1,RC e⟩)
  refine ⟨L,?_,⟨H.1,H.2.1.trans RP.2⟩,?_,?_⟩
  · unfold samplingAdaptiveReducedOutput
    change (samplingAdaptiveRun ed y n (samplingExplicitBitCap n+1) e₀ (samplingAdaptiveFuel n) g L₀).map _=_
    rw [RR]
    rfl
  · exact (by simpa only [seq,Finset.length_sort,Finset.card_univ] using H.2.2.2 :
        L.length≤R.length+Fintype.card E).trans (by omega)
  · intro e
    simpa only [seq,Finset.mem_sort,Finset.mem_univ,if_true] using H.2.2.1 e

theorem sampling_adaptive_actual_output_no_plane (ed : E→Finset V)
    (x : E→ℝ) (q : E→ℚ) (n : ℕ) (hn : 2≤n) (hE : Fintype.card E≤n)
    (hRank : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hp : ∀ e,0<x e)
    (hq : ∀ e,(q e:ℝ)=x e) (hP : ¬∃ S,EligibleSamplingPlane ed x n S)
    (e₀ : E) :
    let y (e : E) := rationalDiscount (ed e).card*q e
    ∃ L, samplingAdaptiveReducedOutput ed y n e₀=some L ∧ SamplingListProbability ed L ∧
      L.length≤1+samplingAdaptiveAcceptCap n+Fintype.card E ∧
      ∀ e,listSampleMarginal e L=y e := by
  classical
  intro y
  have hne (e : E) : (ed e).Nonempty :=
    Finset.card_pos.mp ((by decide : 0<2).trans_le (hRank e).1)
  let v₀ := (hne e₀).choose
  have hI := positive_basic_no_parallel ed x hx hp
  have hRed := no_eligible_plane_gives_reduced_gap ed x n hn hRank hI hx.1 hP
  have hY (e : E) : (y e:ℝ)=edgeMass ed x e := by
    unfold y edgeMass
    rw [Rat.cast_mul,rationalDiscount_cast,hq]
  have hy (e : E) : 0≤y e∧y e≤1 := by
    have hD0 : 0≤discount (ed e).card := sampling_discount_nonneg (hne e).card_pos
    have hD1 : discount (ed e).card≤1 :=
      (sampling_discount_le (by decide) (hne e).card_pos).trans (by norm_num [discount,rankFactor])
    have hX : x e≤1 := feasible_coordinate_le_one ed hne x hx.1 e
    have h0 : (0:ℝ)≤(y e:ℝ) := by rw [hY]; exact mul_nonneg hD0 (hx.1.1 e)
    have h1 : (y e:ℝ)≤1 := by
      rw [hY]
      exact (mul_le_of_le_one_left (hx.1.1 e) hD1).trans hX
    exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  have hStable (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
      (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n := by
    let W := samplingSortedClip y L
    obtain ⟨hV,hMass,hM,_⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 (fun e=>(hy e).1)
    have hP' := actual_sampling_list_is_law ed W hV hMass
    apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw W) n v₀
      hP' (by omega) hE hx hp hI (fun e=>(hRank e).1) hx.1 _ hh hne
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (samplingSortedClip y L):ℝ)≤_
    rw [hM,Rat.cast_min,hY]
    exact min_le_left _ _
  exact sampling_adaptive_reduced_output ed x y n hn e₀ hE hY hy hRed hne hStable

#print axioms sampling_adaptive_reduced_output
#print axioms sampling_adaptive_actual_output_no_plane
end FKS

