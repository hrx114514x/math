import Suite.PrattResumeLabelRefinedPrimeBudget
import Suite.PrattResumeLabelCenteredBaseMoment

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelOffDiagInnerWeight (Y : ℕ→ℝ) (U : ℝ) (q r : ℕ) : ℝ :=
  |Y q*Y r|/((q:ℝ)*(r:ℝ)*(U-Real.log (q:ℝ)-Real.log (r:ℝ)))

/-- Refined off-diagonal sieve error: the real denominator has exactly
the distance to the product cutoff.  It takes the signed outer norm,
not a replacement with a trivial logarithmic coefficient. -/
theorem pratt_label_centered_offdiag_refined_budget
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (c U : ℝ) (hc : |c|≤8) (hU : 2≤U)
    (Q : Finset ℕ) (R : ℕ→Finset ℕ)
    (hQ : ∀ q∈Q,q.Prime)
    (hR : ∀ q∈Q,∀ r∈R q,r.Prime ∧ 2≤U-Real.log (q:ℝ)-Real.log (r:ℝ)) :
    (∑ q∈Q,∑ r∈R q,prattLabelOffDiagInnerWeight (prattLabelCentered g c) U q r)≤
      ((2/Real.log 2+8)*(3+2*prattLabelMertensError))*(1+Real.log U)*
        ∑ q∈Q,|prattLabelCentered g c q|/(q:ℝ) := by
  let Y := prattLabelCentered g c
  let C := 2/Real.log 2+8
  let B := 3+2*prattLabelMertensError
  have hC : 0≤C := by unfold C; positivity
  have hB : 0≤B := by unfold B; linarith [pratt_label_mertens_error_nonneg]
  have hU₀ : 0<U := by linarith
  have hL₀ : 0≤1+Real.log U := by
    have H := Real.log_nonneg (by linarith : 1≤U)
    linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let V := U-Real.log (q:ℝ)
  let k := |Y q|/(q:ℝ)
  have hk : 0≤k := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  by_cases Hn : (R q).Nonempty
  · obtain ⟨r,hr⟩:=Hn
    have hV : 2≤V := by
      have H := (hR q hq r hr).2
      have HH := Real.log_natCast_nonneg r
      unfold V
      linarith
    have hV₀ : 0<V := by linarith
    have hVUp : V≤U := by unfold V; linarith [Real.log_natCast_nonneg q]
    have hLog : Real.log V≤Real.log U := Real.log_le_log hV₀ hVUp
    have hRB := pratt_label_refined_prime_budget (R q) V hV (hR q hq)
    have HH (r : ℕ) (hr : r∈R q) :
        prattLabelOffDiagInnerWeight Y U q r≤
          k*C*(prattLabelPrimeLogWeight r/(V-Real.log (r:ℝ))) := by
      have hr₀ : (0:ℝ)<r := by exact_mod_cast (hR q hq r hr).1.pos
      have hs : 0<V-Real.log (r:ℝ) := by
        have H := (hR q hq r hr).2
        change 2≤V-Real.log (r:ℝ) at H
        linarith
      have hp := pratt_label_centered_actual_pointwise g c hg hc r (hR q hq r hr).1
      unfold prattLabelOffDiagInnerWeight prattLabelPrimeLogWeight
      rw [abs_mul]
      calc
        _ = k*((|Y r|/(r:ℝ))/(V-Real.log (r:ℝ))) := by
          have hq₀ : (0:ℝ)<q := by exact_mod_cast (hQ q hq).pos
          unfold k
          change |Y q| *|Y r|/((q:ℝ)*(r:ℝ)*(V-Real.log (r:ℝ)))=_
          field_simp [hq₀.ne',hr₀.ne',hs.ne'] <;> (try ring) <;> simp
        _ ≤ k*((C*Real.log (r:ℝ)/(r:ℝ))/(V-Real.log (r:ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hp hr₀.le) hs.le) hk
        _ = _ := by ring
    refine (Finset.sum_le_sum HH).trans ?_
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hRB (mul_nonneg hk hC)).trans ?_
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log V≤1+Real.log U) hB)
      (mul_nonneg hk hC))).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp Hn,Finset.sum_empty]
    positivity

#print axioms pratt_label_centered_offdiag_refined_budget
end
end Pratt
