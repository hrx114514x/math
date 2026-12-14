import Suite.PrattResumePressureCrossSuffixBudget

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattCriticalLowTerminalMass (X Y h : ℕ) (σ : ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 2 X).filter (fun p=>p<Y),prattCriticalTailTerm σ h p

theorem pratt_critical_low_terminal_mass_le (X Y h : ℕ) (A σ : ℝ)
    (hσ : 0≤σ) (hY : Y≤prattCriticalSeedCutoff A h) :
    prattCriticalLowTerminalMass X Y h σ ≤
      ((Real.log (2:ℝ))^σ)⁻¹ * prattCriticalSeedMass A h := by
  classical
  let T := Finset.Icc 2 X
  let S := T.filter (fun p=>p<Y ∧ p.Prime ∧ h≤height p)
  let C := ((Real.log (2:ℝ))^σ)⁻¹
  have log2p : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have C0 : 0≤C := inv_nonneg.mpr (Real.rpow_nonneg log2p.le _)
  have e : prattCriticalLowTerminalMass X Y h σ =
      ∑ p∈S, prattCriticalMomentTerm 0 σ p := by
    simp only [prattCriticalLowTerminalMass,S,T,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases H : p<Y <;> by_cases P : p.Prime <;> by_cases J : h≤height p <;>
      simp [H,P,J,prattCriticalTailTerm,prattCriticalMomentTerm]
  rw [e]
  calc
    _ ≤ ∑ p∈S,C*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have ep := (Finset.mem_filter.mp hp).2.2.1
      have ep2 : (2:ℝ)≤p := by exact_mod_cast ep.two_le
      have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) ep2
      have W := Real.rpow_le_rpow log2p.le hL hσ
      have q0 := Real.rpow_pos_of_pos log2p σ
      have q1 := q0.trans_le W
      simp only [prattCriticalMomentTerm,if_pos ep,zero_mul,Real.exp_zero,one_div,mul_inv,C]
      rw [mul_comm ((p:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ q1 q0).mpr W) (by positivity)
    _ = C*∑ p∈S,1/(p:ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ C0
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>by positivity)
      intro p hp
      obtain ⟨hI,hlt,hP,hH⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hI).1,hlt.le.trans hY⟩,hP,hH⟩

theorem prattCriticalTailMass_of_uniform_finite_bound (h : ℕ) (σ B : ℝ) (hσ : 1<σ)
    (H : ∀ X, ∑ p∈Finset.Icc 2 X, prattCriticalTailTerm σ h p≤B) :
    prattCriticalTailMass σ h≤B := by
  have HS := prattCriticalTailTerm_summable σ hσ h
  apply HS.tsum_le_of_sum_range_le
  intro X
  have e : ∑ p∈Finset.range X,prattCriticalTailTerm σ h p =
      ∑ p∈Finset.Icc 2 (X-1),prattCriticalTailTerm σ h p := by
    have E : (Finset.range X).filter (fun p=>2≤p)=Finset.Icc 2 (X-1) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
      omega
    rw [←E,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hP : 2≤p
    · simp [hP]
    · have hNP : ¬p.Prime := fun hp=>hP hp.two_le
      simp [hP,prattCriticalTailTerm,prattCriticalMomentTerm,hNP]
  rw [e]
  exact H (X-1)

#print axioms pratt_critical_low_terminal_mass_le
#print axioms prattCriticalTailMass_of_uniform_finite_bound
end
end Pratt
