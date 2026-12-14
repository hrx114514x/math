import Suite.PrattResumeAttachHugeMain

namespace Pratt
noncomputable section

/-- Literal logarithmic windows used to feed the very-large dyad theorem.
    The dyad assumption log Q ≤ 4v² is the square of the source's
    v ≥ sqrt(log Q)/2 and makes the upper bound uniform in the root. -/
theorem pratt_very_large_root_windows (Q M q m : ℕ)
    (hQ : 0<Q) (hQq : Q<q) (hq : q≤2*Q) (hm : m≤2*M)
    (hV : 2≤Real.log (M:ℝ)) (hLarge : Real.log (Q:ℝ)≤4*(Real.log (M:ℝ))^2) :
    (q:ℝ)≤Real.exp (5*(Real.log (M:ℝ))^2) ∧
      Real.log ((m*q+1:ℕ):ℝ)≤8*(Real.log (M:ℝ))^2 := by
  let v := Real.log (M:ℝ)
  have hMp : 0<M := by
    by_contra! H
    have E : M=0 := by omega
    norm_num [E] at hV
  have hMp' : 0<(M:ℝ) := by exact_mod_cast hMp
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hq' : 0<(q:ℝ) := by exact_mod_cast hQ.trans hQq
  have hLog2 : Real.log 2≤1 := by simpa only [show (2:ℝ)-1=1 by norm_num,show (4:ℝ)-1=3 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hLog4 : Real.log 4≤3 := by simpa only [show (2:ℝ)-1=1 by norm_num,show (4:ℝ)-1=3 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have Hq := Real.log_le_log hq' (show (q:ℝ)≤2*(Q:ℝ) by exact_mod_cast hq)
  rw [Real.log_mul (by norm_num) hQ'.ne'] at Hq
  have hV' : 2≤v := hV
  have Hq' : Real.log (q:ℝ)≤5*v^2 := by
    change Real.log (Q:ℝ)≤4*v^2 at hLarge
    nlinarith only [Hq,hLarge,hLog2,hV',sq_nonneg (v-2)]
  refine ⟨(by rw [← Real.exp_log hq']; exact Real.exp_le_exp.mpr Hq'),?_⟩
  have Hm : m*q+1≤4*M*q := by
    have HH := Nat.mul_le_mul_right q hm
    have Hprod : 0<M*q := Nat.mul_pos hMp (hQ.trans hQq)
    rw [show 4*M*q=4*(M*q) by ring] 
    rw [show 2*M*q=2*(M*q) by ring] at HH
    omega
  have H := Real.log_le_log (by positivity : 0<((m*q+1:ℕ):ℝ))
    (show ((m*q+1:ℕ):ℝ)≤4*(M:ℝ)*(q:ℝ) by exact_mod_cast Hm)
  rw [Real.log_mul (by positivity) hq'.ne',Real.log_mul (by norm_num) hMp'.ne'] at H
  change Real.log ((m*q+1:ℕ):ℝ) ≤ 8*v^2
  change Real.log ((m*q+1:ℕ):ℝ) ≤ Real.log 4+v+Real.log (q:ℝ) at H
  nlinarith only [H,Hq',hLog4,hV',sq_nonneg (v-2)]

#print axioms pratt_very_large_root_windows
end
end Pratt
