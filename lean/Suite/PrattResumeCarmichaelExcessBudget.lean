import Suite.PrattResumeCarmichaelElapsedWord
import Suite.PrattResumePressureGrowingReciprocal
import Suite.PrattResumePressureExactHeightWords

namespace Pratt

def carWordExcess (q : ℕ) : List ℕ→ℕ
  | [] => 0
  | m::w => m.factorization q+carWordExcess (m*q+1) w

theorem carWordExcess_budget (n q : ℕ) (w : List ℕ) (W : cutoffPrimeWord 2 q w) :
    carElapsedWordBudget n q w =
      w.length+carWordExcess q w+n.factorization (readPrimePath q w) := by
  induction w generalizing q with
  | nil => simp [readPrimePath,carElapsedWordBudget,carWordExcess]
  | cons m w ih =>
    have hQ : q.Prime := by simpa [readPrimePath] using (W.2 0 (by simp)).2
    have hM : 0<m := W.1 _ List.mem_cons_self
    have H : cutoffPrimeWord 2 (m*q+1) w := by
      simpa [readPrimePath] using cutoffPrimeWord_suffix W 1 (by simp)
    rw [carElapsedWordBudget,Nat.factorization_mul hM.ne' hQ.ne_zero,
      Finsupp.add_apply,hQ.factorization_self,ih _ H]
    simp only [readPrimePath,carWordExcess,List.length_cons]
    omega

theorem carWordExcess_append {q : ℕ} (u w : List ℕ) :
    carWordExcess q (u++w)=carWordExcess q u+carWordExcess (readPrimePath q u) w := by
  induction u generalizing q with
  | nil => simp [carWordExcess,readPrimePath]
  | cons m u ih => simp [carWordExcess,readPrimePath,ih,Nat.add_assoc]

theorem carWordExcess_pow_le_prod (b q : ℕ) (hq : b≤q) (w : List ℕ) (W : cutoffPrimeWord 2 q w) :
    b^(carWordExcess q w)≤w.prod := by
  induction w generalizing q with
  | nil => simp [carWordExcess]
  | cons m w ih =>
    have m0 : 0<m := W.1 _ List.mem_cons_self
    have hMQ := Nat.mul_le_mul_right q (show 1≤m from m0)
    rw [one_mul] at hMQ
    have hmn : b≤m*q+1 := hq.trans (hMQ.trans (Nat.le_succ _))
    have H : cutoffPrimeWord 2 (m*q+1) w := by
      simpa [readPrimePath] using cutoffPrimeWord_suffix W 1 (by simp)
    have A : b^(m.factorization q)≤m := (Nat.pow_le_pow_left hq _).trans (Nat.ordProj_le _ m0.ne')
    have B := ih _ hmn H
    rw [carWordExcess,pow_add,List.prod_cons]
    exact Nat.mul_le_mul A B

/-- Excess of all actual valuations in a lower section is bounded
by the logarithm of the product of its multipliers, literally,
without modeling path valuations as independent. -/
theorem carWordExcess_log_bound (q : ℕ) (w : List ℕ) (W : cutoffPrimeWord 2 q w) :
    (carWordExcess q w:ℝ)*Real.log (q:ℝ)≤Real.log (readPrimePath q w:ℝ) := by
  have hq : 2≤q := by simpa [readPrimePath] using (W.2 0 (by simp)).1
  have e := carWordExcess_pow_le_prod q q le_rfl w W
  have e' := pratt_prime_word_prod_lower q w
  have hP : w.prod≤q*w.prod := by
    have H := Nat.mul_le_mul_right w.prod (show 1≤q by omega)
    simpa only [one_mul] using H
  have hC : ((q:ℝ)^carWordExcess q w)≤(readPrimePath q w:ℝ) := by
    exact_mod_cast e.trans (hP.trans e')
  have HK := Real.log_le_log (by positivity : 0<(q:ℝ)^carWordExcess q w) hC
  rwa [Real.log_pow] at HK

theorem carWordExcess_cut_bound (q : ℕ) (w : List ℕ) (W : cutoffPrimeWord 2 q w)
    (a T δ : ℝ) (ha : 0<a) (hT : 0<T)
    (low : Real.exp (a*T)≤q) (high : (readPrimePath q w:ℝ)≤Real.exp (T^(1+δ))) :
    (carWordExcess q w:ℝ)≤T^δ/a := by
  have hQ := Real.log_le_log (Real.exp_pos _) low
  rw [Real.log_exp] at hQ
  have hp : 0<(readPrimePath q w:ℝ) := by
    have h := (W.2 w.length le_rfl).2
    rw [List.take_length] at h
    exact_mod_cast h.pos
  have hP := Real.log_le_log hp high
  rw [Real.log_exp] at hP
  have h := (mul_le_mul_of_nonneg_left hQ (by positivity : 0≤(carWordExcess q w:ℝ))).trans
    ((carWordExcess_log_bound q w W).trans hP)
  have E : T^(1+δ)=T*T^δ := by rw [Real.rpow_add hT,Real.rpow_one]
  rw [E,←mul_assoc,mul_comm T (T^δ)] at h
  exact (le_div_iff₀ ha).mpr ((mul_le_mul_right hT).mp h)

#print axioms carWordExcess_cut_bound
end Pratt
