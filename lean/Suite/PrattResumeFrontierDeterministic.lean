import Suite.PrattResumeTinyActualMoment
import Suite.PrattResumeTinyParameters
import Suite.PrattResumePathCoefficients

namespace Pratt
noncomputable section

theorem pratt_tiny_true_weight_domination (q : ℕ) (τ : ℝ) (w : List ℕ)
    (hq : 0<q) (hτ : 0≤τ) (hW : ∀ m∈w,2≤m) :
    0≤τ^w.length*(q:ℝ)/(readPrimePath q w:ℝ) ∧
      τ^w.length*(q:ℝ)/(readPrimePath q w:ℝ)≤(w.map (fun m : ℕ=>τ/(m:ℝ))).prod := by
  exact ⟨by positivity,primePath_harmonic_weight w q hq hW τ hτ⟩

/-- Once all actual prefix labels are in the quadratic window, the
    affine sieve's coefficient cap follows directly from evaluation
    at the positive root, with no extra asymptotic hypothesis. -/
theorem pratt_quadratic_window_coeff_bound (Q q : ℕ) (w : List ℕ)
    (hq : 1≤q) (hLog : 2≤Real.log (Q:ℝ))
    (hW : readPrimePath q w≤Q*Q) :
    ((primePathForm w).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm w).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) := by
  have hQ : 0<(Q:ℝ) := by
    have H : 0<Q := by
      by_contra! E
      have H : Q=0 := Nat.eq_zero_of_le_zero E
      norm_num [H] at hLog
    exact_mod_cast H
  have H : ((Q:ℝ)*(Q:ℝ))≤Real.exp ((Real.log (Q:ℝ))^3) := by
    have E : (Q:ℝ)*(Q:ℝ)=Real.exp (Real.log (Q:ℝ))*Real.exp (Real.log (Q:ℝ)) := by rw [Real.exp_log hQ]
    rw [E,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hX := mul_le_mul_of_nonneg_right hLog (show 0≤Real.log (Q:ℝ) by linarith)
    have HY := mul_le_mul_of_nonneg_right hLog (sq_nonneg (Real.log (Q:ℝ)))
    nlinarith only [hX,HY,hLog]
  have H' : (readPrimePath q w:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) :=
    (show (readPrimePath q w:ℝ)≤(Q:ℝ)*(Q:ℝ) by exact_mod_cast hW).trans H
  have ha : (primePathForm w).1≤readPrimePath q w := by
    rw [primePathForm_read]
    exact ((Nat.mul_le_mul_left _ hq).trans (Nat.le_add_right _ _)).trans' (by simp)
  have hb : (primePathForm w).2≤readPrimePath q w := by rw [primePathForm_read]; omega
  exact ⟨(show ((primePathForm w).1:ℝ)≤readPrimePath q w by exact_mod_cast ha).trans H',
    (show ((primePathForm w).2:ℝ)≤readPrimePath q w by exact_mod_cast hb).trans H'⟩

/-- The frontier lower moment retains 1/(4ℓ) mass at every deletion.
    This is the source's exact 1/log q cutoff and uniform ℓ⁻³
    first-frontier cluster estimate. -/
theorem pratt_tiny_deleted_mass (L u F : ℝ) (k : ℕ)
    (hL : 4≤L) (hu : L≤u) (hu' : u≤2*L)
    (hk : (k:ℝ)≤L) (hF : 1/u<F) :
    1/(4*L)+(k:ℝ)/L^3≤F := by
  have hLp : 0<L := by linarith
  have hup : 0<u := hLp.trans_le hu
  have HL : (k:ℝ)/L^3≤1/(4*L) := by
    rw [div_le_div_iff₀ (pow_pos hLp _) (by positivity),one_mul]
    have H := mul_le_mul_of_nonneg_right hk (show 0≤4*L by positivity)
    have H' := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
    nlinarith only [H,H']
  have HH : 1/(2*L)≤1/u :=
    div_le_div_of_nonneg_left (by norm_num) hup hu'
  exact (show 1/(4*L)+(k:ℝ)/L^3≤1/(2*L) by
    convert add_le_add_left HL (1/(4*L)) using 1 <;> ring).trans (HH.trans hF.le)

#print axioms pratt_quadratic_window_coeff_bound
#print axioms pratt_tiny_deleted_mass
end
end Pratt
