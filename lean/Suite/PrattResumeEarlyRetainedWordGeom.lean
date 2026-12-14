import Suite.PrattResumeEarlyRunLocalRows
import Suite.PrattResumeEarlySmallRetainedLogWindow

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def PrattEarlyRetainedWord (Good : ℕ→Prop) (q p : ℕ) (w : List ℕ) : Prop :=
  PrattEarlyShortWord q p w ∧ ∀ i<w.length,Good (readPrimePath q (w.take i))

theorem pratt_early_retained_word_prefix {q p : ℕ} {w : List ℕ} (h : PrattEarlyShortWord q p w)
    (hq : q.Prime) (i : ℕ) (hi : i≤w.length) :
    PrattEarlyShortWord q (readPrimePath q (w.take i)) (w.take i) ∧
      (readPrimePath q (w.take i)).Prime := by
  induction h generalizing i with
  | empty q =>
    simp only [List.take_nil,readPrimePath]
    exact ⟨PrattEarlyShortWord.empty q,hq⟩
  | @cons q p m w hq' hr hm hshort hTail ih =>
    cases i with
    | zero =>
      simp only [List.take_zero,readPrimePath]
      exact ⟨PrattEarlyShortWord.empty q,hq'⟩
    | succ i =>
      have hi' : i≤w.length := by simp only [List.length_cons] at hi; omega
      obtain ⟨hW,hP⟩ := ih hr i hi'
      simp only [List.take_succ_cons,readPrimePath]
      exact ⟨PrattEarlyShortWord.cons hq' hr hm hshort hW,hP⟩

theorem pratt_early_retained_word_geometry {q p : ℕ} {u : List ℕ} (Good : ℕ→Prop)
    (h : PrattEarlyRetainedWord Good q p u) (hq : q.Prime)
    (w : ℝ) (hw : 1000000≤w) (hLo : w≤Real.log (q:ℝ))
    (hHi : Real.log (q:ℝ)≤3*w^(4/3:ℝ)) (hj : (u.length:ℝ)≤w^(1/32:ℝ)) :
    (∀ i≤u.length,w≤Real.log (readPrimePath q (u.take i):ℝ) ∧
        Real.log (readPrimePath q (u.take i):ℝ)≤w^2) ∧
    (∀ i≤u.length,(readPrimePath q (u.take i)).Prime) := by
  constructor
  · intro i hi
    have H := (pratt_early_retained_word_prefix h.1 hq i hi).1
    exact pratt_early_small_retained_log_window w hw (pratt_early_short_word_yields_run H)
      hLo hHi ((by exact_mod_cast (show (u.take i).length ≤ u.length by simp) : ((u.take i).length:ℝ)≤u.length).trans hj)
  · exact fun i hi=>(pratt_early_retained_word_prefix h.1 hq i hi).2

private theorem seed_short_large_multiplier_ge_two {q m : ℕ}
    (hq : q.Prime) (hQ : 2<q) (hr : (m*q+1).Prime) (hm : 0<m) : 2≤m := by
  by_contra! h
  have hm1 : m=1 := by omega
  subst m
  rw [one_mul] at hr
  have he : 2∣q+1 := by
    obtain ⟨u,hu⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨u+1,by omega⟩
  rcases (Nat.dvd_prime hr).mp he with H|H <;> omega

theorem pratt_early_retained_word_admissible_of_window {q p : ℕ} {u : List ℕ} (Good : ℕ→Prop)
    (h : PrattEarlyRetainedWord Good q p u)
    (w : ℝ) (hw : 1000000≤w)
    (hV : ∀ i<u.length,w≤Real.log (readPrimePath q (u.take i):ℝ) ∧
      Real.log (readPrimePath q (u.take i):ℝ)≤w^2) :
    PrattEarlyRunAdmissible (prattEarlyRunSupport w) (prattEarlyRunStepIn w Good) q u := by
  obtain ⟨hRun,hG⟩ := h
  have hw0 : 0<w := by linarith
  have hw1 : 1≤w := by linarith
  induction hRun with
  | empty q => exact True.intro
  | @cons q p m u hq hr hm hShort hTail ih =>
    have hG0 := hG 0 (by simp)
    have hV0 := hV 0 (by simp)
    simp only [List.take_zero,readPrimePath] at hG0 hV0
    have hq2 : 2<q := by
      by_contra! H
      have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
      have HH := Real.log_le_log hq0 (by exact_mod_cast H : (q:ℝ)≤2)
      have hL2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [HH,hL2,hw,hV0.1]
    have hm2 := seed_short_large_multiplier_ge_two hq hq2 hr hm
    have hU : Real.log (m:ℝ)≤w^2 := by
      apply hShort.le.trans
      exact (Real.rpow_le_rpow (hw0.le.trans hV0.1) hV0.2 (by norm_num)).trans
        (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
          (one_le_pow₀ hw1 : 1≤w^2) (by norm_num : (3/4:ℝ)≤1)))
    have hmU : m≤⌊Real.exp (w^2)⌋₊ := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast hm : (0:ℝ)<m)).mp hU)
    refine ⟨Finset.mem_Icc.mpr ⟨hm2,hmU⟩,⟨hG0,hr,hV0.1,hV0.2,hShort⟩,ih ?_ ?_⟩
    · intro i hi
      simpa only [List.take_succ_cons,readPrimePath] using hV (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
    · intro i hi
      simpa only [List.take_succ_cons,readPrimePath] using hG (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)

theorem pratt_early_retained_terminal_ratio_le_word (Good : ℕ→Prop)
    {q p : ℕ} {u : List ℕ} (h : PrattEarlyRetainedWord Good q p u) (hq : 0<q) :
    (q:ℝ)/(p:ℝ)≤prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) u := by
  have hMass (q p : ℕ) (w : List ℕ) (h : PrattEarlyShortWord q p w) : q*w.prod≤p := by
    induction h with
    | empty q => simp
    | @cons q p m w hq hr hm hS hR ih =>
      exact (show q*(m::w).prod≤(m*q+1)*w.prod by
        simp only [List.prod_cons]; rw [←mul_assoc,mul_comm q m]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)).trans ih
  have hPos (q p : ℕ) (w : List ℕ) (h : PrattEarlyShortWord q p w) : 0<w.prod := by
    induction h with
    | empty q => simp
    | @cons q p m w hq hr hm hS hR ih => exact Nat.mul_pos hm ih
  have hW : prattEarlyDistinctWordWeight (fun m=>1/(m:ℝ)) u=1/(u.prod:ℝ) := by
    clear h
    induction u with
    | nil => simp [prattEarlyDistinctWordWeight]
    | cons m w ih =>
      change 1/(m:ℝ)*prattEarlyDistinctWordWeight _ w=1/(((m*w.prod:ℕ)):ℝ)
      rw [ih,Nat.cast_mul]
      ring
  have hProd0 : (0:ℝ)<u.prod := by exact_mod_cast hPos q p u h.1
  have hP : (0:ℝ)<p := by
    have H := Nat.lt_of_lt_of_le (Nat.mul_pos hq (hPos q p u h.1)) (hMass q p u h.1)
    exact_mod_cast H
  rw [hW]
  exact (div_le_div_iff₀ hP hProd0).mpr
    (by rw [one_mul]; exact_mod_cast hMass q p u h.1)

#print axioms pratt_early_retained_word_admissible_of_window
#print axioms pratt_early_retained_terminal_ratio_le_word
end
end Pratt
