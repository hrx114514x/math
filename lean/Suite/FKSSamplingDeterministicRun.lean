import Suite.FKSSamplingDeterministicUpdate

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Finite deterministic sequence of actual insertions, recording
each exact halving index and stopping as soon as the test is met. -/
def samplingDeterministicRun (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E) :
    ℕ→List (SamplingAtom E)→List (Finset E×ℕ)
  | 0,_ => []
  | N+1,L =>
    match samplingDeterministicUpdate ed y L n B e₀ with
    | none => []
    | some (m,i) => (m,i)::samplingDeterministicRun ed y n B e₀ N
        (LeanSuite.SamplingThinning.mixLaw m ((1/2:ℚ)^i) L)

theorem sampling_deterministic_run_correct (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n B N : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i ∧ y i≤1)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ L, SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let γ := samplingGammaRat n
    let κ := samplingKappaRat n
    let c := 1-(κ:ℝ)^2/(2*(n:ℝ)^2)
    let steps := samplingDeterministicRun ed y n B e₀ N L
    let T := LeanSuite.SamplingThinning.seriesLaw L steps
    steps.length≤N ∧ (steps.map Prod.snd).sum≤B*steps.length ∧ SamplingListProbability ed T ∧
      (samplingListDominates y T γ∨samplingListPotential y T γ≤c^N*samplingListPotential y L γ) := by
  let γ := samplingGammaRat n
  let κ := samplingKappaRat n
  let c := 1-(κ:ℝ)^2/(2*(n:ℝ)^2)
  have hc : 0≤c := by
    unfold c
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity : 0<2*(n:ℝ)^2)).mpr
    have hk := (sampling_rational_update_parameter_bounds n hn).2.1
    have hκ0 : (0:ℝ)≤κ := by change (0:ℝ)≤(samplingKappaRat n:ℝ); exact_mod_cast hk.1.le
    have hκ1 : (κ:ℝ)≤1/4 := by
      have H : (samplingKappaRat n:ℝ)≤((1/4:ℚ):ℝ) := by exact_mod_cast hk.2
      push_cast at H
      exact H
    have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
    have HK := pow_le_pow_left₀ hκ0 hκ1 2
    have HN := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hn₂ 2
    nlinarith only [HK,HN]
  induction N generalizing L with
  | zero =>
    exact ⟨by simp [samplingDeterministicRun],by simp [samplingDeterministicRun],hL,Or.inr (by simp [samplingDeterministicRun,LeanSuite.SamplingThinning.seriesLaw])⟩
  | succ N ih =>
    have hNext := sampling_deterministic_update_correct ed x y L n B hn e₀ hnE hY hy hL hRed hne hExp
      (hStable L hL)
    cases hu : samplingDeterministicUpdate ed y L n B e₀ with
    | none =>
      rw [hu] at hNext
      have hd : samplingListDominates y L γ := hNext
      simp only [samplingDeterministicRun,hu,LeanSuite.SamplingThinning.seriesLaw,List.length_nil,
        List.map_nil,List.sum_nil,Nat.zero_le,Nat.mul_zero,true_and]
      exact ⟨hL,Or.inl hd⟩
    | some mi =>
      obtain ⟨m,i⟩ := mi
      rw [hu] at hNext
      obtain ⟨hi,hGain⟩ : i≤B ∧ SamplingListGainStep ed y γ c L m i := hNext
      let L' := LeanSuite.SamplingThinning.mixLaw m ((1/2:ℚ)^i) L
      let s' := samplingDeterministicRun ed y n B e₀ N L'
      let T' := LeanSuite.SamplingThinning.seriesLaw L' s'
      have H := ih L' hGain.probability
      change s'.length≤N ∧ (s'.map Prod.snd).sum≤B*s'.length ∧ SamplingListProbability ed T' ∧
        (samplingListDominates y T' γ∨samplingListPotential y T' γ≤c^N*samplingListPotential y L' γ) at H
      obtain ⟨hLen,hBits,hP,hC⟩ := H
      simp only [samplingDeterministicRun,hu,LeanSuite.SamplingThinning.seriesLaw,List.length_cons,
        List.map_cons,List.sum_cons]
      change s'.length+1≤N+1 ∧ i+(s'.map Prod.snd).sum≤B*(s'.length+1) ∧
        SamplingListProbability ed T' ∧ (samplingListDominates y T' γ∨
          samplingListPotential y T' γ≤c^(N+1)*samplingListPotential y L γ)
      refine ⟨Nat.succ_le_succ hLen,?_,hP,?_⟩
      · rw [Nat.mul_add,Nat.mul_one]
        omega
      · rcases hC with h|h
        · exact Or.inl h
        · refine Or.inr (h.trans ?_)
          have hh := mul_le_mul_of_nonneg_left hGain.decrease (pow_nonneg hc N)
          change c^N*samplingListPotential y L' γ≤c^N*(c*samplingListPotential y L γ) at hh
          simpa only [pow_succ,mul_assoc] using hh
end

#print axioms sampling_deterministic_run_correct
end FKS
