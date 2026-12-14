import Suite.PrattResumeHarmonicBudget

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_harmonic_multiples (N d : ℕ) (hN : 0<N) (hd : 0<d) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => d ∣ m), 1/(m:ℝ)) ≤
      (1+Real.log (N:ℝ))/(d:ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun m=> d∣m)
  let T := S.image (fun m => m/d)
  have hInj : Set.InjOn (fun m : ℕ => m/d) (S : Set ℕ) := by
    intro m hm n hn hmn
    have hm' := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    have hn' := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    change m/d=n/d at hmn
    rw [hmn,hn'] at hm'
    exact hm'.symm
  have hSub : T ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmN,hmD⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmN⟩ := Finset.mem_Icc.mp hmN
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hmD) hd,
      (Nat.div_le_self _ _).trans hmN⟩
  have heq (m : ℕ) (hm : m ∈ S) :
      1/(m:ℝ) = (1/((m/d:ℕ):ℝ))/(d:ℝ) := by
    have H : (d:ℝ)*((m/d:ℕ):ℝ)=(m:ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    rw [div_div,mul_comm ((m/d:ℕ):ℝ),H]
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  change (∑ m ∈ S,1/(m:ℝ)) ≤ _
  calc
    _ = ∑ m ∈ S,(1/((m/d:ℕ):ℝ))/(d:ℝ) := Finset.sum_congr rfl heq
    _ = (∑ m ∈ T,1/(m:ℝ))/(d:ℝ) := by
      rw [Finset.sum_div,Finset.sum_image hInj]
    _ ≤ (∑ m ∈ Finset.Icc 1 N,1/(m:ℝ))/(d:ℝ) := by
      apply div_le_div_of_nonneg_right _ hdp.le
      exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _=> by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right (pratt_harmonic_upper N hN) hdp.le

#print axioms pratt_harmonic_multiples
end
end Pratt
