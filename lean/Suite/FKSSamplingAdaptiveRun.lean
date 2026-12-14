import Suite.FKSSamplingAdaptiveProgress

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveRun (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E) :
    ℕ → ℚ → List (SamplingAtom E) → Option (List (SamplingAtom E))
  | 0,g,L => if ∀ e,y e≤listSampleMarginal e L then some L else none
  | F+1,g,L =>
    if ∀ e,y e≤listSampleMarginal e L then some L else
      match samplingAdaptiveStep ed y L g n B e₀ with
      | none => none
      | some (g',R) => samplingAdaptiveRun ed y n B e₀ F g' R

def samplingAdaptiveAcceptCap (n : ℕ) : ℕ := ⌈4*(n:ℚ)/samplingAdaptiveDebit n⌉₊

def samplingAdaptiveFuel (n : ℕ) : ℕ := samplingExplicitBitCap n+1+samplingAdaptiveAcceptCap n+1

theorem sampling_adaptive_run_state (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ)
    (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n)
    (F ah ac : ℕ) (g : ℚ) (L : List (SamplingAtom E))
    (hL : SamplingListProbability ed L) (Len : L.length≤1+ac)
    (G : samplingGammaRat n≤g) (GG : g≤(1/2:ℚ)^ah)
    (S : samplingAdaptivePotential y (fun e=>listSampleMarginal e L) g+(ac:ℚ)*samplingAdaptiveDebit n≤4*(n:ℚ))
    (K : samplingAdaptiveFuel n≤F+ah+ac) :
    ∃ R, samplingAdaptiveRun ed y n (samplingExplicitBitCap n+1) e₀ F g L=some R ∧
      SamplingListProbability ed R ∧ R.length≤1+samplingAdaptiveAcceptCap n ∧
      ∀ e,y e≤listSampleMarginal e R := by
  let B := samplingExplicitBitCap n+1
  let A := samplingAdaptiveAcceptCap n
  let β := samplingGammaRat n
  let d := samplingAdaptiveDebit n
  let P (R : List (SamplingAtom E)) (g : ℚ) := samplingAdaptivePotential y (fun e=>listSampleMarginal e R) g
  obtain ⟨⟨BP,B1⟩,_,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have BP' : 0<β := BP
  have B1' : β≤1 := B1
  have NP : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have dP : 0<d := by unfold d samplingAdaptiveDebit; exact lt_min (by positivity) (by positivity)
  have AH (ah : ℕ) (g : ℚ) (G : β≤g) (GG : g≤(1/2:ℚ)^ah) : ah≤B := by
    by_cases J : ah≤B
    · exact J
    · exfalso
      have J' : B+1≤ah := by omega
      obtain ⟨i,E⟩ := Nat.exists_eq_add_of_le J'
      have W : (1/2:ℚ)^i≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have T := mul_le_mul_of_nonneg_left W (show 0≤(1/2:ℚ)^(B+1) by positivity)
      rw [mul_one,←pow_add,←E] at T
      have DB := sampling_adaptive_explicit_retry_bound n hn
      have ST : (1/2:ℚ)^(B+1)<β := by
        rw [pow_succ]
        have DD := mul_le_mul_of_nonneg_right DB (show 0≤(1/2:ℚ) by norm_num)
        have Q := mul_le_mul_of_nonneg_right B1' BP'.le
        change (1/2:ℚ)^B*(1/2)≤β^2*(1/2) at DD
        nlinarith only [DD,Q,BP']
      exact (not_lt_of_ge (G.trans (GG.trans T))) ST
  have AC (L : List (SamplingAtom E)) (g : ℚ) (ac : ℕ)
      (S : P L g+(ac:ℚ)*d≤4*(n:ℚ)) : ac≤A := by
    have P0 : 0≤P L g := by unfold P samplingAdaptivePotential; positivity
    have V : (ac:ℚ)≤4*(n:ℚ)/d := (le_div_iff₀ dP).mpr (by linarith only [P0,S])
    have W : (ac:ℚ)≤(A:ℚ) := V.trans (Nat.le_ceil (4*(n:ℚ)/d))
    exact_mod_cast W
  induction F generalizing ah ac g L with
  | zero =>
    have I := AH ah g G GG
    have J := AC L g ac S
    change B+A+1≤0+ah+ac at K
    omega
  | succ F IH =>
    by_cases C : ∀ e,y e≤listSampleMarginal e L
    · refine ⟨L,by simp [samplingAdaptiveRun,C],hL,Len.trans (by have := AC L g ac S; omega),C⟩
    · have D := sampling_adaptive_actual_progress ed x y L n hn e₀ g G C hnE hY hy hL hRed hne (hStable L hL)
      rcases D with ⟨E,G',PD⟩|⟨M,k,HK,HM,E,HQ,LE,PD⟩
      · have V : g/2≤(1/2:ℚ)^(ah+1) := by rw [pow_succ]; linarith only [GG]
        have Q : P L (g/2)+(ac:ℚ)*d≤4*(n:ℚ) := by linarith only [S,PD]
        obtain ⟨R,RR,RP,RL,RC⟩ := IH (ah+1) ac (g/2) L hL Len G' V Q (by omega)
        exact ⟨R,by simp only [samplingAdaptiveRun,if_neg C,E]; exact RR,RP,RL,RC⟩
      · let L' := LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L
        have Q : P L' g+((ac+1:ℕ):ℚ)*d≤4*(n:ℚ) := by
          push_cast
          linarith only [S,PD]
        have LQ : L'.length≤1+(ac+1) := by change L'.length=L.length+1 at LE; omega
        obtain ⟨R,RR,RP,RL,RC⟩ := IH ah (ac+1) g L' HQ LQ G GG Q (by omega)
        exact ⟨R,by simp only [samplingAdaptiveRun,if_neg C,E]; exact RR,RP,RL,RC⟩

#print axioms sampling_adaptive_run_state
end FKS

