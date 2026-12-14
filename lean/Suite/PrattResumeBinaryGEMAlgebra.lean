import Suite.PrattResumeBinaryModelContraction
import Suite.PrattResumeLabelDepthStickMassLaw

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 900000

theorem pratt_gem_entropy_weighted_binary_toll_finite (U : ℕ→ℝ)
    (hU : ∀ n,U n∈Ioo (0:ℝ) 1) (n : ℕ) :
    (∑ k∈Finset.range n,prattLabelStickResidual U k*prattBinaryToll (U k))=
      1-prattLabelStickResidual U n+
        (∑ k∈Finset.range n,binaryTollLog (prattLabelStickWeight U k))+
          binaryTollLog (prattLabelStickResidual U n) := by
  induction n with
  | zero => simp [prattLabelStickResidual,binaryTollLog]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,pratt_label_stick_residual_succ]
    have p := (pratt_label_stick_finite_mass U hU n).1.ne'
    have pu := (hU n).1.ne'
    have pv := (sub_pos.mpr (hU n).2).ne'
    unfold prattBinaryToll binaryTollLog prattLabelStickWeight
    rw [Real.log_mul pu p,Real.log_mul p pv]
    ring

theorem pratt_gem_binary_children_finite_remainder (U W Z : ℕ→ℝ)
    (hU : ∀ n,U n∈Ioo (0:ℝ) 1)
    (hZ : ∀ n,Z n=prattBinaryToll (U n)+U n*W n+(1-U n)*Z (n+1)) (n : ℕ) :
    Z 0 =
      1-prattLabelStickResidual U n+
      (∑ k∈Finset.range n,binaryTollLog (prattLabelStickWeight U k))+
      binaryTollLog (prattLabelStickResidual U n)+
      (∑ k∈Finset.range n,prattLabelStickWeight U k*W k)+prattLabelStickResidual U n*Z n := by
  have h (n : ℕ) : Z 0 =
      (∑ k∈Finset.range n,prattLabelStickResidual U k*prattBinaryToll (U k))+
      (∑ k∈Finset.range n,prattLabelStickWeight U k*W k)+prattLabelStickResidual U n*Z n := by
    induction n with
    | zero => simp [prattLabelStickResidual]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,pratt_label_stick_residual_succ]
      rw [ih,hZ n,prattLabelStickWeight]
      ring
  rw [←pratt_gem_entropy_weighted_binary_toll_finite U hU n]
  exact h n

theorem pratt_binary_uniform_eq_original_uniform :
    prattBinaryUnitUniform = prattUnitUniform := by
  unfold prattBinaryUnitUniform prattUnitUniform
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

/-- For an independent finite-variance tail the genuine right-spine
residue has geometric square expectation, hence vanishes in L². -/
theorem pratt_gem_independent_tail_exact_squared_remainder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω→ℝ) (n : ℕ) :
    (∫ x : (ℕ→ℝ)×Ω,(prattLabelStickResidual x.1 n*z x.2)^2 ∂prattWalkUniformProduct.prod μ)=
      (1/3:ℝ)^n*(∫ x,z x^2 ∂μ) := by
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun U=>prattLabelStickResidual U n^2) (fun x=>z x^2)]
  have h := (pratt_label_stick_moments n 2).1
  norm_num at h
  rw [h]

#print axioms pratt_gem_independent_tail_exact_squared_remainder
#print axioms pratt_gem_entropy_weighted_binary_toll_finite
#print axioms pratt_gem_binary_children_finite_remainder
end
end Pratt
