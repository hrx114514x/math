import Suite.PrattResumeTotientHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Actual bound on all totient reciprocals in an index band
    W ≤ log h < 2W, uniformly over every finite subfamily. -/
theorem pratt_totient_scale (T : Finset ℕ) (W : ℝ) (hW : (1/2:ℝ) ≤ W)
    (hT : ∀ h ∈ T, 0<h ∧ Real.log (h:ℝ)<2*W) :
    (∑ h ∈ T,1/(h.totient:ℝ)) ≤ (4*Real.exp 1)*W := by
  let N := ⌊Real.exp (2*W)⌋₊
  have hE : 1≤Real.exp (2*W) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hN1 : 1≤N := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by simpa using hE)
  have hN : 0<N := hN1
  have hs : T ⊆ Finset.Icc 1 N := by
    intro h hh
    obtain ⟨ha,hb⟩ := hT h hh
    have hc : (0:ℝ)<h := by exact_mod_cast ha
    have hd := Real.exp_lt_exp.mpr hb
    rw [Real.exp_log hc] at hd
    exact Finset.mem_Icc.mpr ⟨ha, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hd.le⟩
  have hlog : Real.log (N:ℝ)≤2*W := by
    have hu : (0:ℝ)<N := by exact_mod_cast hN
    have H := Real.log_le_log hu (Nat.floor_le (Real.exp_pos (2*W)).le)
    simpa only [Real.log_exp] using H
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 N,1/(h.totient:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ Real.exp 1*(1+Real.log (N:ℝ)) := pratt_totient_harmonic_upper N hN
    _ ≤ Real.exp 1*(4*W) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by ring

#print axioms pratt_totient_scale
end
end Pratt
