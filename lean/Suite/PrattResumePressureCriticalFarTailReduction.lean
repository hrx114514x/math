import Suite.PrattResumePressureGlobalMomentFromActualRows

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- The exact part of the genuine pressure tail strictly beyond the
source's exp(h^A) cutoff, truncated only at the arbitrary bound X. -/
def prattCriticalFarTailMass (A σ : ℝ) (h X : ℕ) : ℝ :=
  ∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalSeedCutoff A h<p),
    prattCriticalTailTerm σ h p

/-- Noncircular far-label reduction: the genuine B_A definition alone
pays every terminal up through exp(h^A), and only the part beyond
that cutoff requires an additional estimate. The additional estimate
is a uniform finite count, not a moment or λ comparison hypothesis. -/
theorem pratt_critical_moment_of_far_tail (A t δ σ C : ℝ)
    (hδ : 0<δ) (hσ : 1<σ) (hL : ((t+δ:ℝ):EReal)<prattCriticalLambda A)
    (HF : ∀ᶠ h : ℕ in atTop,∀ X : ℕ,
      prattCriticalFarTailMass A σ h X≤C*Real.exp (-(t+δ)*(h:ℝ))) :
    Summable (prattCriticalMomentTerm t σ) := by
  classical
  let c := ((Real.log (2:ℝ))^σ)⁻¹
  have c0 : 0≤c := inv_nonneg.mpr (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  apply prattCriticalMoment_summable_of_eventual_tail t δ σ (C+c) hδ hσ
  filter_upwards [HF,prattCriticalSeedMass_eventual_exp_bound A (t+δ) hL] with h hF hA
  apply prattCriticalTailMass_of_uniform_finite_bound h σ _ hσ
  intro X
  have split := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 X)
    (fun p=>p<prattCriticalSeedCutoff A h+1) (prattCriticalTailTerm σ h)
  have rewrite : ((Finset.Icc 2 X).filter (fun p=>¬p<prattCriticalSeedCutoff A h+1)) =
      ((Finset.Icc 2 X).filter (fun p=>prattCriticalSeedCutoff A h<p)) := by
    ext p
    simp only [Finset.mem_filter,Nat.lt_succ_iff,not_le]
  rw [rewrite] at split
  have near : prattCriticalLowTerminalMass X (prattCriticalSeedCutoff A h+1) h σ ≤
      c*prattCriticalSeedMass A h := by
    unfold prattCriticalLowTerminalMass
    let S := (Finset.Icc 2 X).filter (fun p=>p≤prattCriticalSeedCutoff A h ∧ p.Prime ∧ h≤height p)
    have E : (∑ p∈(Finset.Icc 2 X).filter (fun p=>p<prattCriticalSeedCutoff A h+1),
        prattCriticalTailTerm σ h p)=∑ p∈S,prattCriticalMomentTerm 0 σ p := by
      simp only [Finset.sum_filter,S]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases H : p≤prattCriticalSeedCutoff A h <;> by_cases P : p.Prime <;> by_cases J : h≤height p <;>
        simp [show p<prattCriticalSeedCutoff A h+1 ↔ p≤prattCriticalSeedCutoff A h by omega,
          H,P,J,prattCriticalTailTerm,prattCriticalMomentTerm]
    rw [E]
    have Ssub : S⊆prattCriticalSeedSet A h := by
      intro p hp
      obtain ⟨hI,hpA,hP,hH⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,hpA⟩,hP,hH⟩
    have logp : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    calc
      _ ≤ ∑ p∈S,c*(1/(p:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hP := (Finset.mem_filter.mp hp).2.2.1
        have LL := Real.log_le_log (by norm_num : (0:ℝ)<2)
          (show (2:ℝ)≤(p:ℝ) by exact_mod_cast hP.two_le)
        have W := Real.rpow_le_rpow logp.le LL (by linarith : 0≤σ)
        have W0 := Real.rpow_pos_of_pos logp σ
        simp only [prattCriticalMomentTerm,if_pos hP,zero_mul,Real.exp_zero,one_div,mul_inv,c]
        rw [mul_comm ((p:ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (W0.trans_le W) W0).mpr W) (by positivity)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg Ssub (fun _ _ _=>by positivity)) c0
  rw [←split]
  have N := near.trans (mul_le_mul_of_nonneg_left hA c0)
  have F := hF X
  change (∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalSeedCutoff A h<p),
    prattCriticalTailTerm σ h p)≤_ at F
  exact (add_le_add N F).trans_eq (by ring)

/-- The exact missing direction λ_A≤λ follows from a uniform,
exponentially small far-terminal estimate for every strictly
subcritical rate; it is not an implication of Uρ or of λ≤λ_A. -/
theorem pratt_critical_abscissa_eq_of_far_tail (A : ℝ)
    (HF : ∀ t : ℝ, 0<t → (t:EReal)<prattCriticalLambda A →
      ∃ δ σ C : ℝ, 0<δ ∧ 1<σ ∧ ((t+δ:ℝ):EReal)<prattCriticalLambda A ∧
      ∀ᶠ h : ℕ in atTop,∀ X : ℕ,
        prattCriticalFarTailMass A σ h X≤C*Real.exp (-(t+δ)*(h:ℝ))) :
    prattCriticalLambda A=prattExponentialMomentBoundary := by
  have Z : (0:EReal)≤prattExponentialMomentBoundary := by
    apply le_sSup
    exact ⟨0,⟨le_rfl,2,by norm_num,prattCriticalMoment_zero_summable 2 (by norm_num)⟩,by simp⟩
  refine le_antisymm ?_ (prattExponentialMomentBoundary_le_lambda A)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  cases r using EReal.rec with
  | bot => exact bot_le
  | top => exact (not_lt_of_ge le_top hr).elim
  | coe t =>
    by_cases h : 0<t
    · obtain ⟨δ,σ,C,hδ,hσ,hL,H⟩:=HF t h hr
      exact le_sSup ⟨t,⟨h.le,σ,by linarith,pratt_critical_moment_of_far_tail A t δ σ C hδ hσ hL H⟩,rfl⟩
    · exact (show (t:EReal)≤0 by exact_mod_cast le_of_not_gt h).trans Z

#print axioms pratt_critical_moment_of_far_tail
#print axioms pratt_critical_abscissa_eq_of_far_tail
end
end Pratt
