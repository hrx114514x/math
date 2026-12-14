import Suite.PrattResumeFrontierDeterministic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

/-- A word of actual tiny links with the cutoff viewed at each current
    parent prime; this is not a constant multiplier cap. -/
def prattTinyWord (b : ℝ) : ℕ→List ℕ→Prop
  | _,[] => True
  | q,m::w => 2≤m ∧ (m:ℝ)≤(Real.log (q:ℝ))^b ∧ prattTinyWord b (m*q+1) w

theorem pratt_tiny_actual_log_step (b : ℝ) (q m : ℕ)
    (hq : 1<q) (hm : 2≤m) (hM : (m:ℝ)≤(Real.log (q:ℝ))^b) :
    Real.log ((m*q+1:ℕ):ℝ)≤Real.log (q:ℝ)+b*Real.log (Real.log (q:ℝ))+1 := by
  have hqp : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hmp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hlogP : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have Hlog := Real.log_le_log hmp hM
  rw [Real.log_rpow hlogP] at Hlog
  have H₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at H₂
  have Hnat : m*q+1≤2*m*q := by
    have H : 0<m*q := Nat.mul_pos (by omega) (by omega)
    rw [show 2*m*q=2*(m*q) by ring]
    omega
  have H := Real.log_le_log (by positivity : 0<((m*q+1:ℕ):ℝ))
    (show ((m*q+1:ℕ):ℝ)≤(2:ℝ)*m*q by exact_mod_cast Hnat)
  rw [Real.log_mul (by positivity) hqp.ne',Real.log_mul (by norm_num) hmp.ne'] at H
  linarith only [H,Hlog,H₂]

theorem pratt_tiny_word_log_envelope (b u d : ℝ) (q : ℕ) (w : List ℕ)
    (hb : 0≤b) (hu : 0<u) (hd : 0≤d) (hq : 1<q)
    (hB : b*Real.log (2*u)+1≤d)
    (hStart : Real.log (q:ℝ)+(w.length:ℝ)*d≤2*u)
    (hWord : prattTinyWord b q w) :
    Real.log (readPrimePath q w:ℝ)≤Real.log (q:ℝ)+(w.length:ℝ)*d := by
  induction w generalizing q with
  | nil => simp [readPrimePath]
  | cons m w ih =>
    obtain ⟨hm,hM,hW⟩:=hWord
    have hq' : 1<m*q+1 := by have H : 0<m*q := Nat.mul_pos (by omega) (by omega); omega
    have hlog : Real.log (q:ℝ)≤2*u :=
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hd)).trans hStart
    have HS := pratt_tiny_actual_log_step b q m hq hm hM
    have HL : b*Real.log (Real.log (q:ℝ))+1≤d :=
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Real.log_pos (by exact_mod_cast hq)) hlog) hb) _).trans hB
    have H : Real.log ((m*q+1:ℕ):ℝ)≤Real.log (q:ℝ)+d := by linarith only [HS,HL]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hStart ⊢
    change Real.log (readPrimePath (m*q+1) w:ℝ)≤_
    have HH := ih (m*q+1) hq' (by nlinarith only [hStart,H]) hW
    nlinarith only [HH,H]

/-- In every prefix shorter than the allowed tiny window, actual prime
    labels remain under the same logarithmic envelope. -/
theorem pratt_tiny_prefix_log_envelope (b u d : ℝ) (q : ℕ) (w : List ℕ)
    (hb : 0≤b) (hu : 0<u) (hd : 0≤d) (hq : 1<q)
    (hB : b*Real.log (2*u)+1≤d)
    (hStart : Real.log (q:ℝ)+(w.length:ℝ)*d≤2*u)
    (hWord : prattTinyWord b q w) (i : ℕ) :
    Real.log (readPrimePath q (w.take i):ℝ)≤Real.log (q:ℝ)+(w.length:ℝ)*d := by
  have Hprefix : prattTinyWord b q (w.take i) := by
    clear hq hStart
    induction w generalizing q i with
    | nil => simp [prattTinyWord]
    | cons m w ih =>
      cases i with
      | zero => trivial
      | succ i => exact ⟨hWord.1,hWord.2.1,ih _ hWord.2.2 i⟩
  have hLen : ((w.take i).length:ℝ)≤w.length := by
    exact_mod_cast (show (w.take i).length≤w.length by rw [List.length_take]; exact Nat.min_le_right _ _)
  exact (pratt_tiny_word_log_envelope b u d q (w.take i) hb hu hd hq hB
    (by exact (add_le_add_left (mul_le_mul_of_nonneg_right hLen hd) _).trans hStart)
    Hprefix).trans (add_le_add_left (mul_le_mul_of_nonneg_right hLen hd) _)

#print axioms pratt_tiny_word_log_envelope
#print axioms pratt_tiny_prefix_log_envelope
end
end Pratt
