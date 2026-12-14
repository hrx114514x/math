import Suite.PPTV23PoissonMoments

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem poissonWeight_chebyshev (lam r : ℝ) (lp : 0≤lam) (rp : 0<r)
    (bad : ℕ→Prop) [DecidablePred bad]
    (dist : ∀ j,bad j → r≤|(j:ℝ)-lam|) :
    (∑' n, if bad n then poissonWeight lam n else 0)≤lam/r^2 := by
  let f (n : ℕ) := if bad n then poissonWeight lam n else 0
  have f0 (n : ℕ) : 0≤f n := by dsimp [f]; split <;> first | exact le_rfl | exact poissonWeight_nonneg _ lp _
  have le (n : ℕ) : f n ≤ poissonWeight lam n := by dsimp [f]; split <;> simp [poissonWeight_nonneg _ lp _]
  have hf := Summable.of_nonneg_of_le f0 le (poissonWeight_summable lam)
  have p (n : ℕ) : r^2*f n≤((n:ℝ)-lam)^2*poissonWeight lam n := by
    by_cases b : bad n
    · have z := dist n b
      have s := pow_le_pow_left₀ rp.le z 2
      rw [sq_abs] at s
      simp only [f,if_pos b]
      exact mul_le_mul_of_nonneg_right s (poissonWeight_nonneg _ lp _)
    · simp only [f,if_neg b,mul_zero]
      exact mul_nonneg (sq_nonneg _) (poissonWeight_nonneg _ lp _)
  have B := (hf.mul_left (r^2)).tsum_le_tsum p (poissonWeight_variance lam).1
  rw [tsum_mul_left,(poissonWeight_variance lam).2] at B
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  simpa only [mul_comm] using B

theorem cyclic_clock_wrap_count_concentrates (m K : ℕ) (h : 0<K) :
    (∑' n, if n/K≠m then poissonWeight (((m:ℝ)+1/2)*K) n else 0)≤
      (4*(m:ℝ)+2)/(K:ℝ) := by
  let c := ((m:ℝ)+1/2)*K
  have kR : 0<(K:ℝ) := by exact_mod_cast h
  have near (n : ℕ) (hn : n/K≠m) : (K:ℝ)/2≤|(n:ℝ)-c| := by
    by_cases l : n < m*K
    · have ll : (n:ℝ)<(m:ℝ)*K := by exact_mod_cast l
      dsimp [c]
      exact le_trans (by nlinarith) (neg_le_abs _)
    · have l' : m*K≤n := le_of_not_gt l
      have s := (Nat.le_div_iff_mul_le h).mpr l'
      have h' : m+1≤n/K := by omega
      have r : (m+1)*K≤n := (Nat.le_div_iff_mul_le h).mp h'
      have r' : ((m:ℝ)+1)*K≤(n:ℝ) := by exact_mod_cast r
      dsimp [c]
      exact le_trans (by nlinarith) (le_abs_self _)
  have e := poissonWeight_chebyshev c ((K:ℝ)/2) (by dsimp [c]; positivity) (by positivity)
    (fun n => n/K≠m) near
  apply e.trans
  dsimp [c]
  have R : (K:ℝ)≠0 := kR.ne'
  rw [show (((m:ℝ)+1/2)*K)/((K:ℝ)/2)^2=(4*(m:ℝ)+2)/(K:ℝ) by field_simp; ring]

#print axioms cyclic_clock_wrap_count_concentrates
end
end LeanSuite.PPTSlot
