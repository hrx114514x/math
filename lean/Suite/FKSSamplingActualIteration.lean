import Suite.FKSSamplingRationalDichotomy

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def SamplingListProbability (ed : E→Finset V) (L : List (SamplingAtom E)) : Prop :=
  LeanSuite.SamplingThinning.admissible (Matching ed) L ∧ samplingListMass L=1

def samplingListPotential (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) : ℝ :=
  LeanSuite.SamplingProgress.normSq (actualListDeficit y L γ)

def samplingListDominates (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) : Prop :=
  ∀ e, y e+γ/2≤samplingLawListMarginal e L

structure SamplingListGainStep (ed : E→Finset V) (y : E→ℚ) (γ : ℚ) (c : ℝ)
    (L : List (SamplingAtom E)) (M : Finset E) (k : ℕ) : Prop where
  feasibleMove : Matching ed M
  probability : SamplingListProbability ed (LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L)
  decrease : samplingListPotential y (LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L) γ≤
    c*samplingListPotential y L γ

/-- A finite run of the actual list update produces either a dominating
law early or precisely the requisite contracted potential. This uses
actual inserted atoms and their dyadic indices, not an assumed sequence
of marginal vectors. -/
theorem actual_sampling_list_run (ed : E→Finset V) (y : E→ℚ) (γ : ℚ) (c : ℝ)
    (hc : 0≤c) (N : ℕ) (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (hNext : ∀ S,SamplingListProbability ed S→
      samplingListDominates y S γ∨∃ M k,SamplingListGainStep ed y γ c S M k) :
    ∃ steps : List (Finset E×ℕ), steps.length≤N ∧
      let R := LeanSuite.SamplingThinning.seriesLaw L steps
      SamplingListProbability ed R ∧
        (samplingListDominates y R γ∨samplingListPotential y R γ≤c^N*samplingListPotential y L γ) := by
  induction N generalizing L with
  | zero =>
    exact ⟨[],by simp, hL, Or.inr (by simp [LeanSuite.SamplingThinning.seriesLaw])⟩
  | succ N ih =>
    rcases hNext L hL with H|⟨M,k,HS⟩
    · exact ⟨[],by simp,hL,Or.inl H⟩
    · let L' := LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L
      obtain ⟨s,hs,hR,H⟩ := ih L' HS.probability
      refine ⟨(M,k)::s,by simpa only [List.length_cons] using Nat.succ_le_succ hs,hR,?_⟩
      rcases H with H|H
      · exact Or.inl H
      · refine Or.inr (H.trans ?_)
        calc
          c^N*samplingListPotential y L' γ≤c^N*(c*samplingListPotential y L γ) :=
            mul_le_mul_of_nonneg_left HS.decrease (pow_nonneg hc _)
          _ = c^(N+1)*samplingListPotential y L γ := by rw [pow_succ]; ring

theorem sampling_list_norm_implies_dominance (y : E→ℚ) (L : List (SamplingAtom E))
    (γ : ℚ) (hγ : 0≤γ) (hNorm : samplingListPotential y L γ≤((γ:ℝ)/2)^2) :
    samplingListDominates y L γ := by
  intro e
  have H := LeanSuite.SamplingProgress.stopping_of_normSq
    (fun i=>(y i:ℝ)) (fun i=>(samplingLawListMarginal i L:ℝ)) (by exact_mod_cast hγ) hNorm e
  have H' : ((y e+γ/2:ℚ):ℝ)≤(samplingLawListMarginal e L:ℝ) := by push_cast; exact H
  exact_mod_cast H'

theorem sampling_list_contraction_exponential_cutoff (c r γ S : ℝ) (n N : ℕ)
    (hc : c=1-r) (hC : 0≤c) (hγ : 0<γ) (hn : 0<n)
    (hS : S≤4*(n:ℝ)) (hN : Real.log (16*(n:ℝ)/γ^2)≤(N:ℝ)*r) :
    c^N*S≤(γ/2)^2 := by
  have h₀ : c^N*S≤c^N*(4*(n:ℝ)) := mul_le_mul_of_nonneg_left hS (pow_nonneg hC _)
  have hExp : c^N≤Real.exp (-(N:ℝ)*r) := by
    have hB : c≤Real.exp (-r) := by linarith only [hc,Real.add_one_le_exp (-r)]
    have H := pow_le_pow_left₀ hC hB N
    rw [← Real.exp_nat_mul] at H
    simpa only [mul_neg,neg_mul] using H
  have hlink : 16*(n:ℝ)/γ^2≤Real.exp ((N:ℝ)*r) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hN
  have hU : Real.exp (-(N:ℝ)*r)*(4*(n:ℝ))≤(γ/2)^2 := by
    have H := (div_le_iff₀ (show 0<γ^2 by positivity)).mp hlink
    rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [H]
  exact h₀.trans ((mul_le_mul_of_nonneg_right hExp (by positivity)).trans hU)

#print axioms actual_sampling_list_run
#print axioms sampling_list_contraction_exponential_cutoff
end
end FKS
