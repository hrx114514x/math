import Suite.PrattResumeEarlyWordCoding
import Suite.PrattResumeEarlyRetainedDyadCover
import Suite.PrattResumeEarlyShortRunTailSmallCutoff

namespace Pratt
open Set Classical
noncomputable section
set_option maxHeartbeats 6500000

theorem pratt_early_short_word_split_at {q p : ℕ} {u : List ℕ}
    (h : PrattEarlyShortWord q p u) (hq : q.Prime) (i : ℕ) (hi : i≤u.length) :
    PrattEarlyShortWord q (readPrimePath q (u.take i)) (u.take i) ∧
    (readPrimePath q (u.take i)).Prime ∧
      PrattEarlyShortWord (readPrimePath q (u.take i)) p (u.drop i) := by
  induction h generalizing i with
  | empty q =>
    simp only [List.take_nil,List.drop_nil,readPrimePath]
    exact ⟨PrattEarlyShortWord.empty q,hq,PrattEarlyShortWord.empty q⟩
  | @cons q p m u hQ hR hm hS hT ih =>
    cases i with
    | zero =>
      simp only [List.take_zero,List.drop_zero,readPrimePath]
      exact ⟨PrattEarlyShortWord.empty q,hQ,PrattEarlyShortWord.cons hQ hR hm hS hT⟩
    | succ i =>
      have hI : i≤u.length := by simp only [List.length_cons] at hi; omega
      obtain ⟨hPre,hPrime,hTail⟩ := ih hR i hI
      simp only [List.take_succ_cons,List.drop_succ_cons,readPrimePath]
      exact ⟨PrattEarlyShortWord.cons hQ hR hm hS hPre,hPrime,hTail⟩

theorem pratt_early_long_initial_geometry (M q m : ℕ)
    (hM : 0<M) (hq : q.Prime) (hm : M<m) (hm' : m≤2*M)
    (hLong : (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)) :
    let w := Real.log (M:ℝ)
    w≤Real.log (m*q+1:ℕ) ∧
    Real.log (m*q+1:ℕ)≤4*(1+w)^(4/3:ℝ) := by
  let w := Real.log (M:ℝ)
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hw := Real.log_natCast_nonneg M
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hr : M≤m*q+1 := by
    have H := Nat.le_mul_of_pos_right m hq.pos
    omega
  refine ⟨Real.log_le_log hM0 (by exact_mod_cast hr),?_⟩
  have hMu := Real.log_le_log hm0 (by exact_mod_cast hm' : (m:ℝ)≤2*(M:ℝ))
  rw [Real.log_mul (by norm_num) hM0.ne'] at hMu
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hL : (Real.log (q:ℝ))^(3/4:ℝ)≤1+w := hLong.trans (by linarith only [hMu,h₂])
  have hL' := Real.rpow_le_rpow (Real.rpow_nonneg (Real.log_natCast_nonneg q) _) hL
    (by norm_num : (0:ℝ)≤4/3)
  rw [←Real.rpow_mul (Real.log_natCast_nonneg q),show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one] at hL'
  have hP : m*q+1≤2*m*q := by
    have hPos : 0<m*q := Nat.mul_pos (by omega) hq.pos
    nlinarith only [hPos]
  have hR := Real.log_le_log (show (0:ℝ)<(m*q+1:ℕ) by positivity)
    (by exact_mod_cast hP : ((m*q+1:ℕ):ℝ)≤2*(m:ℝ)*(q:ℝ))
  rw [Real.log_mul (by positivity) hq0.ne',Real.log_mul (by norm_num) hm0.ne'] at hR
  have hU : 1+w≤(1+w)^(4/3:ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hw] : 1≤1+w) (by norm_num : (1:ℝ)≤4/3))
  change Real.log (m*q+1:ℕ)≤4*(1+w)^(4/3:ℝ)
  linarith only [hR,hU,hL',hMu,h₂,hw]

theorem pratt_early_bounded_short_terminal {r p : ℕ} {u : List ℕ}
    (h : PrattEarlyShortWord r p u) (B : ℝ) (hB : 0≤B)
    (hr : Real.log (r:ℝ)≤B) :
    Real.log (p:ℝ)≤(32*B+8)*(1+(u.length:ℝ))^44 := by
  apply pratt_early_short_run_long_tail_small_cutoff (pratt_early_short_word_yields_run h) 0 B
    (by norm_num) hB
  · simpa using hr
  · rw [Real.zero_rpow (by norm_num : (1/32:ℝ)≠0)]
    positivity

#print axioms pratt_early_short_word_split_at
#print axioms pratt_early_long_initial_geometry
#print axioms pratt_early_bounded_short_terminal
end
end Pratt
