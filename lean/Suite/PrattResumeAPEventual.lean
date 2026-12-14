import Suite.PrattResumeAPDyadic

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Simple quantitative absorption: polynomially many dyads can be unioned
    by lowering the exponential rate by a factor two, for all sufficiently
    large Q. -/
theorem pratt_AP_negligible_scale (Q : ℕ) (η : ℝ) (hη : 0<η)
    (hQ : Real.exp (Real.exp (max 2 (132/η)))≤(Q:ℝ)) :
    22*(Real.log (Real.log (Q:ℝ)))^2≤η*Real.log (Q:ℝ) := by
  let V := max 2 (132/η)
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  have hL : Real.exp V ≤ L := by
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQ)).mpr hQ
  have hLp : 0<L := (Real.exp_pos _).trans_le hL
  have hU : V≤U := (Real.le_log_iff_exp_le hLp).mpr hL
  have hU0 : 0≤U := (by norm_num : (0:ℝ)≤2).trans ((le_max_left _ _).trans hU)
  have hηU : 132≤η*U := by
    have H := (le_max_right (2:ℝ) (132/η)).trans hU
    exact (div_le_iff₀ hη).mp H |>.trans_eq (mul_comm U η)
  have hEng := Real.pow_div_factorial_le_exp U hU0 3
  norm_num at hEng
  rw [show Real.exp U=L from Real.exp_log hLp] at hEng
  have H := mul_le_mul_of_nonneg_left hEng hη.le
  have H' := mul_le_mul_of_nonneg_right hηU (sq_nonneg U)
  change 22*U^2≤η*L
  nlinarith

/-- Lemma 2's negligibly exceptional actual moderate successor bounds, uniformly
    for every multiplier scale and all large Q, with no remaining growth
    hypothesis beyond the explicit absolute scale threshold. -/
theorem pratt_manuscript_AP_eventual :
    ∃ B A : ℝ, 10 < B ∧ 0 < A ∧ ∀ (η : ℝ), 0 < η → η ≤ 1/4 →
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀,
      let ℓ := Real.log (Q:ℝ)
      let U := Real.log ℓ
      let H := η*ℓ/U
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ (Q:ℝ)*Real.exp (-H/2) ∧
        ∀ j < Q, (Q+1+j).Prime → j ∉ E → ∀ i : ℕ,
          let M : ℕ := 2^i
          let v := Real.log (M:ℝ)
          B*U ≤ v → v ≤ 2*ℓ →
          (dyadicPrimeSuccessorCount M (Q+1+j):ℝ) ≤
            A*(M:ℝ)*((1+H/v)/ℓ+1/(v*(1+Real.log (v/U))^2)) := by
  obtain ⟨B,A,hB,hA,hSome⟩ := pratt_manuscript_AP_power_two
  refine ⟨B,A,hB,hA,?_⟩
  intro η hη hη'
  let cap : ℝ := max (Real.exp (10000+Real.exp 2)) (Real.exp (Real.exp (max 2 (132/η))))
  refine ⟨⌈cap⌉₊,?_⟩
  intro Q hQ
  have hc : cap≤(Q:ℝ) := (Nat.le_ceil cap).trans (by exact_mod_cast hQ)
  exact hSome Q η ((le_max_left _ _).trans hc) hη hη'
    (pratt_AP_negligible_scale Q η hη ((le_max_right _ _).trans hc))

#print axioms pratt_manuscript_AP_eventual
end
end Pratt
