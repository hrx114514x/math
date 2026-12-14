import Suite.FKSSamplingThresholdLawGap
import Suite.FKSGroupGainRigidityTwo

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Padding the purely combinatorial parameter to five suffices to use
the exact same price parameters for the rank-only increased target.
No edge is added to the actual hypergraph. -/
theorem gain_old_sampler_epsilon_le_increased_gap (n : ℕ) (hn : 5 ≤ n) :
    samplingEps n ≤ (1/10^6:ℝ)/(2*(n:ℝ)^3) := by
  have hN : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith only [hN]
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hN 5
  have H' : (2:ℝ) ≤ (1/1000)*(n:ℝ)^5 := by norm_num at H ⊢; linarith only [H]
  unfold samplingEps
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show (n:ℝ)^8=(n:ℝ)^5*(n:ℝ)^3 by rw [← pow_add]]
  have Hmul := mul_le_mul_of_nonneg_right H' (pow_nonneg hn0.le 3)
  nlinarith only [Hmul]

theorem gain_reduced_target_produces_actual_sampler_law_gap (ed : E → Finset V) (y : E → ℝ)
    (P : Finset E → ℝ) (n : ℕ) (hn : 5 ≤ n) (hP : ∀ m,0 ≤ P m)
    (hr : ∀ e,1 ≤ (ed e).card∧(ed e).card ≤ n)
    (hy : ∀ e,0 ≤ y e)
    (hTar : ∀ e,marginal P e ≤ (1+(1/10^28)/((ed e).card:ℝ)^3)*y e)
    (hGap : gainResidualCliqueGap ed Finset.univ y (1/10^6)) :
    HasSamplingLawCliqueGap ed P n := by
  intro Q hQ
  have H := gain_increased_uniform_clique_gap ed Finset.univ Q y (marginal P) n (by omega)
    (Finset.subset_univ _) (fun e _=>(hr e).1) (fun e _=>(hr e).2)
    (fun e he f hf _=>Finset.not_disjoint_iff_nonempty_inter.mpr (hQ e he f hf))
    (fun e _=>hy e)
    (fun e _=>Finset.sum_nonneg (fun m _=>by unfold marginal at *; split <;> simp [hP m]))
    (fun e _=>hTar e) hGap
  exact H.trans (sub_le_sub_left (gain_old_sampler_epsilon_le_increased_gap n hn) 1)

#print axioms gain_reduced_target_produces_actual_sampler_law_gap
end
end FKS
