import Suite.PrattResumePressureCriticalTailSummation
import Mathlib.Analysis.PSeries

namespace Pratt
noncomputable section

private def logSeriesMajorant (σ : ℝ) (n : ℕ) : ℝ :=
  let x := (max 2 n:ℕ)
  1/((x:ℝ)*(Real.log (x:ℝ))^σ)

private theorem logSeriesMajorant_nonneg (σ : ℝ) (n : ℕ) :
    0≤logSeriesMajorant σ n := by
  have h : (1:ℝ)<(max 2 n:ℕ) := by
    exact_mod_cast (show 1<max 2 n from (by decide : 1<2).trans_le (le_max_left _ _))
  have hl := Real.log_pos h
  unfold logSeriesMajorant
  dsimp
  positivity

private theorem logSeriesMajorant_anti (σ : ℝ) (hσ : 0≤σ) {m n : ℕ}
    (h : m≤n) : logSeriesMajorant σ n≤logSeriesMajorant σ m := by
  have hm : (1:ℝ)<(max 2 m:ℕ) := by
    exact_mod_cast (show 1<max 2 m from (by decide : 1<2).trans_le (le_max_left _ _))
  have he : ((max 2 m:ℕ):ℝ)≤(max 2 n:ℕ) := by
    exact_mod_cast max_le_max_left 2 h
  have lm := Real.log_pos hm
  have henn : Real.log ((max 2 m:ℕ):ℝ)≤Real.log ((max 2 n:ℕ):ℝ) :=
    Real.log_le_log (by linarith) he
  unfold logSeriesMajorant
  dsimp
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul he (Real.rpow_le_rpow lm.le henn hσ) (by positivity) (by positivity)

/-- The true prime moment at t=0 is summable for every σ>1,
in fact dominated by the all-integer logarithmic series. -/
theorem prattCriticalMoment_zero_summable (σ : ℝ) (hσ : 1<σ) :
    Summable (prattCriticalMomentTerm 0 σ) := by
  have log2p : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have major : Summable (logSeriesMajorant σ) := by
    apply (summable_condensed_iff_of_nonneg (logSeriesMajorant_nonneg σ)
      (fun _ _ _ h => logSeriesMajorant_anti σ (by linarith) h)).mp
    apply (summable_nat_add_iff 1).mp
    have P := ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)).mul_left
      ((Real.log (2:ℝ))^σ)⁻¹
    convert P using 1
    funext k
    have ht : 2≤(2:ℕ)^(k+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    unfold logSeriesMajorant
    simp only [max_eq_right ht,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [Real.mul_rpow (by positivity) log2p.le]
    have W : 0<((k:ℝ)+1)^σ := by positivity
    push_cast
    field_simp [pow_ne_zero _ (by norm_num : (2:ℝ)≠0),
      (Real.rpow_pos_of_pos log2p _).ne',W.ne']
    <;> ring
  apply Summable.of_nonneg_of_le (prattCriticalMomentTerm_nonneg 0 σ) _ major
  intro n
  classical
  by_cases p : n.Prime
  · simp only [prattCriticalMomentTerm,if_pos p,zero_mul,Real.exp_zero,
      logSeriesMajorant,max_eq_right p.two_le]
    exact le_rfl
  · simp only [prattCriticalMomentTerm,if_neg p]
    exact logSeriesMajorant_nonneg σ n

theorem prattCriticalTailTerm_summable (σ : ℝ) (hσ : 1<σ) (h : ℕ) :
    Summable (prattCriticalTailTerm σ h) := by
  apply Summable.of_nonneg_of_le (prattCriticalTailTerm_nonneg σ h) _
    (prattCriticalMoment_zero_summable σ hσ)
  intro p
  unfold prattCriticalTailTerm
  split
  · exact le_rfl
  · exact prattCriticalMomentTerm_nonneg 0 σ p

#print axioms prattCriticalMoment_zero_summable
#print axioms prattCriticalTailTerm_summable
end
end Pratt
