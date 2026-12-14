import Suite.PrattV14LabelCost

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelCentered (g : ℕ→ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  labelCost g p-c*Real.log (p:ℝ)

def prattLabelLogLoss (p : ℕ) : ℝ :=
  Real.log (p:ℝ)-(∑ q∈children p,Real.log (q:ℝ))

def prattRepeatedPrimeLog (n : ℕ) : ℝ :=
  ∑ q∈n.primeFactors,((n.factorization q-1:ℕ):ℝ)*Real.log (q:ℝ)

/-- Actual centered recursion of the labels supplement, without any
    external input or limiting assumptions on c. -/
theorem pratt_label_centered_recursion (g : ℕ→ℝ) (c : ℝ) {p : ℕ} (hp : 2<p) :
    prattLabelCentered g c p = (∑ q∈children p,prattLabelCentered g c q) +
      (g p-c*prattLabelLogLoss p) := by
  unfold prattLabelCentered prattLabelLogLoss
  rw [labelCost_step g hp,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

theorem pratt_repeated_prime_log_exact (n : ℕ) (hn : 0<n) :
    Real.log (n:ℝ)= (∑ q∈n.primeFactors, Real.log (q:ℝ)) + prattRepeatedPrimeLog n := by
  classical
  have H := Nat.factorization_prod_pow_eq_self hn.ne'
  change (∏ q∈n.primeFactors,q^(n.factorization q))=n at H
  have H' : (∏ q∈n.primeFactors,(q:ℝ)^(n.factorization q))=(n:ℝ) := by exact_mod_cast H
  calc
    _ = ∑ q∈n.primeFactors,(n.factorization q:ℝ)*Real.log (q:ℝ) := by
      rw [←H',Real.log_prod]
      · simp only [Real.log_pow]
      · intro q hq
        have Hp := (Nat.prime_of_mem_primeFactors hq).pos
        positivity
    _ = _ := by
      unfold prattRepeatedPrimeLog
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      have hQ := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors hq)
      rw [Nat.cast_sub (Nat.succ_le_of_lt hQ),Nat.cast_one]
      ring

/-- Exact multiplicity loss plus a small source-root correction. -/
theorem pratt_label_log_loss_envelope (p : ℕ) (hp : p.Prime) :
    0≤prattLabelLogLoss p ∧
      prattLabelLogLoss p≤Real.log 2+prattRepeatedPrimeLog (p-1) := by
  have H := children_log_sum_le hp
  refine ⟨sub_nonneg.mpr H,?_⟩
  have Hp₂ := hp.two_le
  have HP : 0<p-1 := by omega
  have HL := pratt_repeated_prime_log_exact (p-1) HP
  have H' : Real.log (p:ℝ)≤Real.log 2+Real.log ((p-1:ℕ):ℝ) := by
    have Hq := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast hp.pos)
      (show (p:ℝ)≤2*((p-1:ℕ):ℝ) by exact_mod_cast (show p≤2*(p-1) by omega))
    rw [Real.log_mul (by norm_num) (by exact_mod_cast HP.ne')] at Hq
    exact Hq
  unfold prattLabelLogLoss children
  linarith only [H',HL]

#print axioms pratt_label_centered_recursion
#print axioms pratt_label_log_loss_envelope
end
end Pratt
