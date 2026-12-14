import Suite.PrattResumeDyadicTwoStepRate
import Suite.PrattV14FinitePrattAP

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

/-- Unconditional pointwise successor count in every multiplier dyad:
    this supplies the manuscript's very-large multiplier input without
    having to assume or import Brun–Titchmarsh. -/
theorem pratt_pointwise_successor_dyad (M n : ℕ) (hM : 2≤M) (hn : n.Prime) :
    (dyadicPrimeSuccessorCount M n:ℝ) ≤ (250000*Real.exp 2)*(M:ℝ)/Real.log (M:ℝ) := by
  classical
  let v := Real.log (M:ℝ)
  let t := v/1952
  let Test (x : ℕ) := (n*(M+1+x)+1).Prime
  have hM1 : (1:ℝ)<M := by exact_mod_cast (by omega : 1<M)
  have hM0 : 0<M := by omega
  have hv : 0<v := Real.log_pos hM1
  have hExp : (1:ℝ)≤Real.exp 2 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  by_cases hL : Real.log 2≤t
  · have ht0 : 0<t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hL
    have h1952 : 1952*t≤v := by unfold t; linarith
    have hInit : ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊, p∣n→p=n := by
      intro p hp h
      exact ((Nat.dvd_prime hn).mp h).resolve_left (Finset.mem_filter.mp hp).2.ne_one
    have hExpM : Real.exp t≤(M:ℝ) := by
      rw [← Real.exp_log (show (0:ℝ)<M by exact_mod_cast hM0)]
      exact Real.exp_le_exp.mpr (by change t≤v; linarith)
    have hAvoid : ∀ x<M, Test x → ∀ p∈cutoffPrimes ⌊Real.exp t⌋₊,
        4≤p → ¬p∣n →
        ¬(p∣n*(M+1+x)+1 ∨ p∣0*(n*(M+1+x)+1)+1) := by
      intro x hx hT p hp hp4 _ H
      have hPrime := (Finset.mem_filter.mp hp).2
      have hB := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
      have hPM : p≤M := by
        have hH := (show (p:ℝ)≤⌊Real.exp t⌋₊ by exact_mod_cast hB).trans
          ((Nat.floor_le (Real.exp_pos _).le).trans hExpM)
        exact_mod_cast hH
      have Hbig : M < n*(M+1+x)+1 := by
        have H := Nat.mul_le_mul_right (M+1+x) hn.one_lt.le
        simp only [one_mul] at H
        omega
      rcases H with h₁|h₂
      · rcases (Nat.dvd_prime hT).mp h₁ with H'|H'
        · exact hPrime.ne_one H'
        · exact (Nat.ne_of_lt (hPM.trans_lt Hbig)) H'
      · simpa only [zero_mul,zero_add,Nat.dvd_one,hPrime.ne_one] using h₂
    have H := pratt_dyadic_two_step_rate M n 0 t hM0 hL h1952 hInit Test hAvoid
    simp only [if_true] at H
    have HE :
        dyadicPrimeSuccessorCount M n =
          ∑ x∈Finset.range M, if Test x then (1:ℤ) else 0 := by
      unfold dyadicPrimeSuccessorCount
      have HM : Finset.Ioc M (2*M)=(Finset.range M).image (fun x=>M+1+x) := by
        ext x
        simp only [Finset.mem_Ioc,Finset.mem_image,Finset.mem_range]
        constructor
        · intro hx
          exact ⟨x-(M+1),by omega,by omega⟩
        · rintro ⟨i,hi,rfl⟩
          omega
      rw [HM,Finset.sum_image (by intro a _ b _ H; omega)]
      simp [Test,Nat.mul_comm]
    rw [HE]
    refine H.trans ?_
    unfold t
    have Hbig : 128*1952≤(250000:ℝ) := by norm_num
    change 128*Real.exp 2*(M:ℝ)*(1/(v/1952))≤250000*Real.exp 2*(M:ℝ)/v
    rw [one_div,inv_div]
    have HEq : 128*Real.exp 2*(M:ℝ)*(1952/v) =
      (128*1952)*(Real.exp 2*(M:ℝ)/v) := by ring
    rw [HEq,show 250000*Real.exp 2*(M:ℝ)/v=250000*(Real.exp 2*(M:ℝ)/v) by ring]
    exact mul_le_mul_of_nonneg_right Hbig (by positivity)
  · have hlog2 : Real.log 2≤1 := by
      have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    have hv' : v≤1952 := by unfold t at hL; linarith
    have HC : (dyadicPrimeSuccessorCount M n:ℝ)≤M := by
      have H : dyadicPrimeSuccessorCount M n≤(M:ℤ) := by
        unfold dyadicPrimeSuccessorCount
        calc
          _ ≤ ∑ m ∈ Finset.Ioc M (2*M),(1:ℤ) := Finset.sum_le_sum (by intro m _; split <;> decide)
          _ = _ := by have H : (Finset.Ioc M (2*M)).card=M := by simp [Nat.card_Ioc]; omega
                      simp [H]
      exact_mod_cast H
    refine HC.trans ?_
    apply (le_div_iff₀ hv).mpr
    have Hpos : (0:ℝ)≤M := by positivity
    have H := mul_le_mul_of_nonneg_right hv' Hpos
    have H' := mul_le_mul_of_nonneg_right hExp Hpos
    nlinarith only [H,H',Hpos]

#print axioms pratt_pointwise_successor_dyad
end
end Pratt
