import Suite.FKSSamplingActualIteration

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem actual_sampling_list_run_capped (ed : E→Finset V) (y : E→ℚ) (γ : ℚ) (c : ℝ)
    (hc : 0≤c) (N B : ℕ) (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (hNext : ∀ S,SamplingListProbability ed S→
      samplingListDominates y S γ∨∃ M k,k≤B ∧ SamplingListGainStep ed y γ c S M k) :
    ∃ steps : List (Finset E×ℕ), steps.length≤N ∧ (steps.map Prod.snd).sum≤B*steps.length ∧
      let R := LeanSuite.SamplingThinning.seriesLaw L steps
      SamplingListProbability ed R ∧
        (samplingListDominates y R γ∨samplingListPotential y R γ≤c^N*samplingListPotential y L γ) := by
  induction N generalizing L with
  | zero =>
    exact ⟨[],by simp,by simp,hL,Or.inr (by simp [LeanSuite.SamplingThinning.seriesLaw])⟩
  | succ N ih =>
    rcases hNext L hL with H|⟨M,k,hk,HS⟩
    · exact ⟨[],by simp,by simp,hL,Or.inl H⟩
    · let L' := LeanSuite.SamplingThinning.mixLaw M ((1/2:ℚ)^k) L
      obtain ⟨s,hs,hSum,hR,H⟩ := ih L' HS.probability
      have hNew : (((M,k)::s).map Prod.snd).sum≤B*((M,k)::s).length := by
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
      refine ⟨(M,k)::s,by simpa only [List.length_cons] using Nat.succ_le_succ hs,hNew,hR,?_⟩
      rcases H with H|H
      · exact Or.inl H
      · refine Or.inr (H.trans ?_)
        calc
          c^N*samplingListPotential y L' γ≤c^N*(c*samplingListPotential y L γ) :=
            mul_le_mul_of_nonneg_left HS.decrease (pow_nonneg hc _)
          _ = c^(N+1)*samplingListPotential y L γ := by rw [pow_succ]; ring

#print axioms actual_sampling_list_run_capped
end
end FKS
