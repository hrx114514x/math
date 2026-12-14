import Suite.FKSSamplingAdaptiveOracle

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveDebit (n : ℕ) : ℚ :=
  min ((n:ℚ)*(samplingGammaRat n)^2) ((n:ℚ)*(samplingGammaRat n)^4/2)

theorem sampling_adaptive_actual_progress (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n : ℕ) (hn : 2≤n) (e₀ : E) (g : ℚ)
    (G : samplingGammaRat n≤g) (H : ¬∀ e,y e≤listSampleMarginal e L)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let B := samplingExplicitBitCap n+1
    let P (g' : ℚ) (R : List (SamplingAtom E)) := samplingAdaptivePotential y (fun e=>listSampleMarginal e R) g'
    (samplingAdaptiveStep ed y L g n B e₀=some (g/2,L) ∧
      samplingGammaRat n≤g/2 ∧ P (g/2) L≤P g L) ∨
    (∃ M k, k≤B ∧ Matching ed M ∧
      let R := mixLaw M ((1/2:ℚ)^k) L
      samplingAdaptiveStep ed y L g n B e₀=some (g,R) ∧ SamplingListProbability ed R ∧
      R.length=L.length+1 ∧ P g R≤P g L-samplingAdaptiveDebit n) := by
  dsimp only
  let B := samplingExplicitBitCap n+1
  let β := samplingGammaRat n
  obtain ⟨⟨BG,_⟩,_,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have BP : 0<β := BG
  have GP : 0<g := BP.trans_le G
  have N : 0<n := by omega
  have NQ : 0<(n:ℚ) := by exact_mod_cast N
  obtain ⟨M,F,HM,gate⟩ := sampling_adaptive_actual_oracle ed x y L n hn e₀ g GP H hnE hY hy hL hRed hne hStable
  let s := samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g
  let D := samplingDeficitMaximum y L g e₀
  by_cases T : s<(n:ℚ)*g*D
  · have BB : samplingLambdaRat n/2 < (n:ℚ)*g := lt_of_not_ge
      (fun J=>not_lt_of_ge (gate J) T)
    have Q : 4*β<g := by
      apply (lt_of_mul_lt_mul_left (a:=(n:ℚ))) ?_ NQ.le
      calc
        _ = samplingLambdaRat n/2 := by unfold β samplingGammaRat; field_simp [NQ.ne']; ring
        _ < _ := BB
    have L := sampling_adaptive_actual_step_halves ed y L M e₀ g n B GP.le H F T
    exact Or.inl ⟨L.1,by linarith only [Q,BP],L.2⟩
  · have Q := sampling_adaptive_actual_step_accepts ed y L M hL HM e₀ g β BP G n B N hnE H F
      (sampling_adaptive_explicit_retry_bound n hn) (le_of_not_gt T)
    obtain ⟨k,K,E,PR,LEN,DEC⟩ := Q
    have W : samplingAdaptiveDebit n≤min ((n:ℚ)*g^2) ((n:ℚ)*g^4/2) := by
      unfold samplingAdaptiveDebit
      exact min_le_min
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ BP.le G 2) NQ.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ BP.le G 4) NQ.le) (by norm_num))
    exact Or.inr ⟨M,k,K,HM,E,PR,LEN,DEC.trans (by linarith only [W])⟩

#print axioms sampling_adaptive_actual_progress
end FKS

