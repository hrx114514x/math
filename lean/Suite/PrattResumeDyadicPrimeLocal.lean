import Suite.PrattResumeDyadicTwoStepRate

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

/-- Actual prime and local tests used in the path-sieve dyads. The
    optional second test is omitted exactly at h=0. -/
def prattTwoStepPrimeTest (n h m : ℕ) : Prop :=
  (n*m+1).Prime ∧ (h=0 ∨ (h*(n*m+1)+1).Prime)

def prattTwoStepLocalTest (P n h m : ℕ) : Prop :=
  (n*m+1).Coprime P ∧ (h=0 ∨ (h*(n*m+1)+1).Coprime P)

instance (n h m : ℕ) : Decidable (prattTwoStepPrimeTest n h m) := by
  unfold prattTwoStepPrimeTest
  infer_instance

instance (P n h m : ℕ) : Decidable (prattTwoStepLocalTest P n h m) := by
  unfold prattTwoStepLocalTest
  infer_instance

theorem pratt_dyadic_two_step_prime (M n h : ℕ) (t : ℝ)
    (hM : 0<M) (hn : n.Prime) (ht : Real.log 2≤t) (htM : 1952*t≤Real.log (M:ℝ)) :
    (∑ x ∈ Finset.range M,if prattTwoStepPrimeTest n h (M+1+x) then (1:ℤ) else 0 : ℤ) ≤
      128*Real.exp 2*(M:ℝ)*
        (if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2) := by
  classical
  have ht0 : 0<t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le ht
  have hExpM : Real.exp t≤(M:ℝ) := by
    rw [← Real.exp_log (show (0:ℝ)<M by exact_mod_cast hM)]
    exact Real.exp_le_exp.mpr (by linarith only [ht0,htM])
  apply pratt_dyadic_two_step_rate M n h t hM ht htM
  · intro p hp hpn
    exact ((Nat.dvd_prime hn).mp hpn).resolve_left (Finset.mem_filter.mp hp).2.ne_one
  · intro x hx hT p hp hp4 _ H
    have hpP := (Finset.mem_filter.mp hp).2
    have hB := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hPM : p≤M := by
      exact_mod_cast (show (p:ℝ)≤⌊Real.exp t⌋₊ by exact_mod_cast hB).trans
        ((Nat.floor_le (Real.exp_pos _).le).trans hExpM)
    have hBig : M < n*(M+1+x)+1 := by
      have HH := Nat.mul_le_mul_right (M+1+x) hn.one_lt.le
      simp only [one_mul] at HH
      omega
    rcases H with h₁|h₂
    · rcases (Nat.dvd_prime hT.1).mp h₁ with H'|H'
      · exact hpP.ne_one H'
      · exact (Nat.ne_of_lt (hPM.trans_lt hBig)) H'
    · rcases hT.2 with H0|HPrime
      · subst h
        simp [hpP.ne_one] at h₂
      · have hp0 : 1≤h := by
          by_contra HH
          have hz : h=0 := by omega
          simp only [hz,zero_mul,zero_add] at HPrime
          exact Nat.not_prime_one HPrime
        have Hbig' : M<h*(n*(M+1+x)+1)+1 := by
          have HH := Nat.mul_le_mul_right (n*(M+1+x)+1) hp0
          simp only [one_mul] at HH
          omega
        rcases (Nat.dvd_prime HPrime).mp h₂ with H'|H'
        · exact hpP.ne_one H'
        · exact (Nat.ne_of_lt (hPM.trans_lt Hbig')) H'

theorem pratt_dyadic_two_step_local (M P n h : ℕ) (t : ℝ)
    (hM : 0<M) (hn : n.Coprime P) (ht : Real.log 2≤t) (htM : 1952*t≤Real.log (M:ℝ))
    (hP : ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,p∣P) :
    (∑ x ∈ Finset.range M,if prattTwoStepLocalTest P n h (M+1+x) then (1:ℤ) else 0 : ℤ) ≤
      128*Real.exp 2*(M:ℝ)*
        (if h=0 then 1/t else ((h:ℝ)/(h.totient:ℝ))/t^2) := by
  classical
  have hc (p v : ℕ) (hp : p∈cutoffPrimes ⌊Real.exp t⌋₊) (h : v.Coprime P) : ¬p∣v := by
    intro hv
    have H := Nat.dvd_gcd hv (hP p hp)
    rw [h.gcd_eq_one,Nat.dvd_one] at H
    exact (Finset.mem_filter.mp hp).2.ne_one H
  apply pratt_dyadic_two_step_rate M n h t hM ht htM
  · intro p hp hd
    exact (hc p n hp hn hd).elim
  · intro x _ hT p hp _ _ E
    rcases E with E₁|E₂
    · exact hc p _ hp hT.1 E₁
    · rcases hT.2 with H0|HC
      · subst h
        simp [(Finset.mem_filter.mp hp).2.ne_one] at E₂
      · exact hc p _ hp HC E₂

#print axioms pratt_dyadic_two_step_prime
#print axioms pratt_dyadic_two_step_local
end
end Pratt
