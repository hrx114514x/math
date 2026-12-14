import Suite.PrattResumeEulerTimeCard

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Early appearance at *any* time through J is bounded by one
ancestry-weighted row, including time zero. There is no spurious factor
J from summing fixed-time cardinalities. -/
theorem pratt_euler_early_window_weighted (S : Finset ℕ) (n J : ℕ) (z : ℝ)
    (hn : 0<n) (hz : 0<z) (hz' : z≤1) :
    ((prattEulerWindowLabels S n 0 J).card:ℝ) ≤
      z^(-(J:ℤ))*∑ p∈n.primeFactors,prattFullEarlyMass z p := by
  apply pratt_early_weighted_card_of_ancestry z hz hz' J n
  intro q hq
  obtain ⟨_,k,_,hk,hAct⟩ := (pratt_euler_window_labels_mem S n 0 J q hn).mp hq
  obtain ⟨p,hp,d,hd,hC⟩ := ancestry_of_iterated_totient hn k q hAct
  exact ⟨p,hp,d,hd.trans hk,hC⟩

/-- Numerical conversion of a raw f_z mass cap into a single
exponential early-window bound; z may depend on the desired early
threshold but is fixed across the finite candidate set. -/
theorem pratt_euler_early_window_of_mass_cap (S : Finset ℕ) (n J : ℕ) (z T c η : ℝ)
    (hn : 0<n) (hz : 0<z) (hz' : z≤1) (hT : 0≤T)
    (hJ : (J:ℝ)≤c*T)
    (hMass : ∑ p∈n.primeFactors,prattFullEarlyMass z p≤Real.exp ((z+η)*T)) :
    ((prattEulerWindowLabels S n 0 J).card:ℝ) ≤
      Real.exp ((z-c*Real.log z+η)*T) := by
  have hZ : 0≤z^(-(J:ℤ)) := by positivity
  have H := (pratt_euler_early_window_weighted S n J z hn hz hz').trans
    (mul_le_mul_of_nonneg_left hMass hZ)
  apply H.trans
  have he : z^(-(J:ℤ))=Real.exp (-(J:ℝ)*Real.log z) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos hz]
    push_cast
    congr 1
    ring
  rw [he,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hLog : Real.log z≤0 := Real.log_nonpos hz.le hz'
  have hMult := mul_le_mul_of_nonneg_right hJ (show 0≤-Real.log z by linarith)
  nlinarith only [hMult]

#print axioms pratt_euler_early_window_of_mass_cap
end
end Pratt
