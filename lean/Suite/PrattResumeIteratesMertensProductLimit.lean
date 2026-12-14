import Suite.PrattResumeIteratesMertensReciprocalLimit
import Suite.PrattResumeIteratesTotientExtremalEnvelope
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter
open scoped Topology BigOperators Classical
noncomputable section

def prattMertensEulerCorrection (p : ℕ) : ℝ :=
  if p.Prime then Real.log (prattProfileEulerFactor p)-1/(p:ℝ) else 0

/-- Absolute convergence of the real log Euler-factor correction,
shown directly with 0≤log(p/(p−1))−1/p≤2/p². -/
theorem pratt_mertens_euler_correction_bounds (p : ℕ) :
    0≤prattMertensEulerCorrection p ∧
      prattMertensEulerCorrection p≤2*(1/(p:ℝ)^2) := by
  by_cases P : p.Prime
  · have hp : (2:ℝ)≤p := by exact_mod_cast P.two_le
    have p0 : 0<(p:ℝ) := by linarith
    have q0 : 0<(p:ℝ)-1 := by linarith
    have Eq : prattProfileEulerFactor p=(p:ℝ)/((p:ℝ)-1) := by
      unfold prattProfileEulerFactor
      field_simp [q0.ne'] <;> ring
    have hA := Real.log_le_sub_one_of_pos (div_pos p0 q0)
    have hB := Real.log_le_sub_one_of_pos (div_pos q0 p0)
    have eA : (p:ℝ)/((p:ℝ)-1)-1=1/((p:ℝ)-1) := by field_simp [q0.ne'] <;> ring
    have eB : ((p:ℝ)-1)/(p:ℝ)-1= -(1/(p:ℝ)) := by field_simp [p0.ne'] <;> ring
    rw [eA,←Eq] at hA
    rw [eB,←inv_div,Real.log_inv,←Eq] at hB
    rw [prattMertensEulerCorrection,if_pos P]
    refine ⟨by linarith only [hB],?_⟩
    apply (sub_le_sub_right hA _).trans
    have E : 1/((p:ℝ)-1)-1/(p:ℝ)=1/((p:ℝ)*((p:ℝ)-1)) := by
      field_simp [q0.ne',p0.ne'] <;> ring
    rw [E,←div_eq_mul_one_div]
    apply (div_le_div_iff₀ (mul_pos p0 q0) (sq_pos_of_pos p0)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) p0.le]
  · simp only [prattMertensEulerCorrection,if_neg P,le_refl,true_and]
    positivity

theorem pratt_mertens_euler_correction_summable : Summable prattMertensEulerCorrection := by
  refine Summable.of_nonneg_of_le (fun p=>(pratt_mertens_euler_correction_bounds p).1)
    (fun p=>(pratt_mertens_euler_correction_bounds p).2) ?_
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left 2

theorem pratt_mertens_log_euler_factor_splitting (t : ℝ) :
    Real.log (prattProfileEulerProduct ⌊Real.exp t⌋₊) =
      prattMertensPrimeReciprocal t +
        ∑ p∈Finset.range (⌊Real.exp t⌋₊+1),prattMertensEulerCorrection p := by
  let N := ⌊Real.exp t⌋₊
  let P := prattProfilePrimeCut N
  have cut : (Finset.range (N+1)).filter Nat.Prime=P := by
    ext p
    simp only [P,prattProfilePrimeCut,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    exact ⟨fun ⟨h,hp⟩=>⟨⟨hp.two_le,by omega⟩,hp⟩,fun ⟨⟨h,hN⟩,hp⟩=>⟨by omega,hp⟩⟩
  have cut' : (Finset.Icc 1 N).filter Nat.Prime=P := by
    ext p
    simp only [P,prattProfilePrimeCut,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun ⟨⟨h,hN⟩,hp⟩=>⟨⟨hp.two_le,hN⟩,hp⟩,fun ⟨⟨h,hN⟩,hp⟩=>⟨⟨by omega,hN⟩,hp⟩⟩
  have hP (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp hp).2
  unfold prattProfileEulerProduct prattMertensPrimeReciprocal
  change Real.log (∏ p∈P,prattProfileEulerFactor p)=
    (∑ p∈(Finset.Icc 1 N).filter Nat.Prime,1/(p:ℝ))+
      ∑ p∈Finset.range (N+1),prattMertensEulerCorrection p
  rw [Real.log_prod _ _ (fun p hp=>by
    have H := prattProfileEulerFactor_ge_one p (hP p hp).two_le
    linarith),cut']
  have EC : (∑ p∈Finset.range (N+1),prattMertensEulerCorrection p)=
      ∑ p∈P,prattMertensEulerCorrection p := by
    rw [←cut,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [h,prattMertensEulerCorrection]
  rw [EC,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [prattMertensEulerCorrection,if_pos (hP p hp)]
  ring

/-- The real Euler product divided by log of the cutoff tends to a
positive constant. It is given by the sum of the true reciprocal
residual and the correction series; identifying it with exp(γ) is
a distinct analytic question. -/
theorem pratt_mertens_euler_product_positive_limit :
    ∃ B : ℝ, Tendsto prattMertensReciprocalResidual atTop (𝓝 B) ∧
      Tendsto (fun t : ℝ=>prattProfileEulerProduct ⌊Real.exp t⌋₊/t) atTop
        (𝓝 (Real.exp (B+∑' p : ℕ,prattMertensEulerCorrection p))) := by
  obtain ⟨B,hB,_⟩ := pratt_mertens_prime_reciprocal_limit
  have Q : Tendsto (fun t : ℝ=>⌊Real.exp t⌋₊+1) atTop atTop :=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop)
  have S := pratt_mertens_euler_correction_summable.hasSum.tendsto_sum_nat.comp Q
  have T := Real.continuous_exp.continuousAt.tendsto.comp (hB.add S)
  refine ⟨B,hB,T.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t hT
  have t0 : 0<t := by linarith
  have m0 : 0<prattProfileEulerProduct ⌊Real.exp t⌋₊ :=
    Finset.prod_pos (fun p hp=>lt_of_lt_of_le zero_lt_one
      (prattProfileEulerFactor_ge_one p (Finset.mem_filter.mp hp).2.two_le))
  change Real.exp (prattMertensReciprocalResidual t+
     ∑ p∈Finset.range (⌊Real.exp t⌋₊+1),prattMertensEulerCorrection p)=_
  rw [show prattMertensReciprocalResidual t+
      (∑ p∈Finset.range (⌊Real.exp t⌋₊+1),prattMertensEulerCorrection p)=
      Real.log (prattProfileEulerProduct ⌊Real.exp t⌋₊)-Real.log t by
        rw [pratt_mertens_log_euler_factor_splitting,prattMertensReciprocalResidual]
        ring,←Real.log_div m0.ne' t0.ne',Real.exp_log (div_pos m0 t0)]

#print axioms pratt_mertens_euler_correction_summable
#print axioms pratt_mertens_log_euler_factor_splitting
#print axioms pratt_mertens_euler_product_positive_limit
end
end Pratt
