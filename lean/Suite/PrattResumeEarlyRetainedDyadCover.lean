import Suite.PrattResumeEarlyRetainedPrimeRows

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The actual source restriction on a long link implies the tighter
affine start window used in row (3) on all sufficiently large dyads. -/
theorem pratt_early_long_link_multiplier_window (M q m : ℕ)
    (hw : 1000000≤Real.log (M:ℝ)) (hm : M<m) (hm' : m≤2*M)
    (hLong : (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)) :
    let w:=Real.log (M:ℝ)
    Real.log (q:ℝ)≤3*w^(4/3:ℝ)-2*w := by
  let w := Real.log (M:ℝ)
  have hw' : 1000000≤w := hw
  have hw1 : 1≤w := by linarith only [hw']
  have hw0 := zero_lt_one.trans_le hw1
  have hM0 : (0:ℝ)<M := by
    by_contra! H
    have hZ : M=0 := by exact_mod_cast (le_antisymm H (by positivity))
    norm_num [hZ] at hw
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have H := Real.log_le_log hm0 (by exact_mod_cast hm' : (m:ℝ)≤2*(M:ℝ))
  rw [Real.log_mul (by norm_num) hM0.ne'] at H
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hQ : (Real.log (q:ℝ))^(3/4:ℝ)≤(9/8:ℝ)*w := hLong.trans (by linarith only [H,h₂,hw'])
  have hQU := Real.rpow_le_rpow (Real.rpow_nonneg (Real.log_natCast_nonneg q) _) hQ
    (show (0:ℝ)≤4/3 by norm_num)
  rw [←Real.rpow_mul (Real.log_natCast_nonneg q),show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (by norm_num : (0:ℝ)≤9/8) hw0.le] at hQU
  have hS : (9/8:ℝ)^(4/3:ℝ)≤2 := by
    calc
      _ ≤ (9/8:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num [Real.rpow_two]
  have hFinal := hQU.trans (mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hw0.le _))
  have h₈ : (8:ℝ)^(1/3:ℝ)=2 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hW := Real.rpow_le_rpow (show (0:ℝ)≤8 by norm_num) (show 8≤w by linarith only [hw'])
    (show (0:ℝ)≤1/3 by norm_num)
  rw [h₈] at hW
  change Real.log (q:ℝ)≤3*w^(4/3:ℝ)-2*w
  have hY : 2*w≤w^(4/3:ℝ) := by
    calc
      _ ≤ w*w^(1/3:ℝ) := by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left hW hw0.le
      _ = _ := by
        nth_rw 1 [←Real.rpow_one w]
        rw [←Real.rpow_add hw0,show (1+1/3:ℝ)=4/3 by norm_num]
  linarith only [hFinal,hY]

/-- Every qualifying native word lies in the finite families summed in
the two true retained rows, rather than merely sharing a chain length. -/
theorem pratt_early_retained_family_mem_of_actual
    (Good : ℕ→Prop) (M a b j x : ℕ) (w : ℝ) (hw : 1000000≤w)
    {u : List ℕ} {p : ℕ} (h : PrattEarlyRetainedWord Good (a*(M+1+x)+b) p u)
    (hq : (a*(M+1+x)+b).Prime)
    (hLo : w≤Real.log (a*(M+1+x)+b:ℕ))
    (hHi : Real.log (a*(M+1+x)+b:ℕ)≤3*w^(4/3:ℝ))
    (hLen : u.length=j) (hj : (j:ℝ)≤w^(1/32:ℝ)) :
    u∈prattEarlyRetainedFamily Good M a b j w x := by
  let q := a*(M+1+x)+b
  have hLenR : (u.length:ℝ)≤w^(1/32:ℝ) := by simpa only [hLen] using hj
  have hWindow := (pratt_early_retained_word_geometry Good h hq w hw hLo hHi hLenR).1
  have hA := pratt_early_retained_word_admissible_of_window Good h w hw (fun i hi=>hWindow i hi.le)
  have hU (q : ℕ) (u : List ℕ) (h : PrattEarlyRunAdmissible (prattEarlyRunSupport w)
      (prattEarlyRunStepIn w Good) q u) :
      PrattEarlyRunAdmissible (prattEarlyRunSupport w) (fun _ _=>True) q u := by
    induction u generalizing q with
    | nil => exact True.intro
    | cons m u ih => exact ⟨h.1,True.intro,ih (m*q+1) h.2.2⟩
  have hRead' {r p : ℕ} {u : List ℕ} (H : PrattEarlyShortWord r p u) : readPrimePath r u=p := by
    induction H with
    | empty r => rfl
    | cons _ _ _ _ _ ih => exact ih
  have hRead := hRead' h.1
  simp only [prattEarlyRetainedFamily,Finset.mem_filter]
  exact ⟨(pratt_early_run_words_in_mem _ _ _ _ _).mpr ⟨hLen,hU _ _ hA⟩,hRead.symm ▸ h⟩

#print axioms pratt_early_long_link_multiplier_window
#print axioms pratt_early_retained_family_mem_of_actual
end
end Pratt
