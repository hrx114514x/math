import Mathlib.NumberTheory.VonMangoldt
import Suite.PrattResumeLabelMarkedReindex

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_von_mangoldt_exact (n : ℕ) :
    prattLabelVonMangoldt n=ArithmeticFunction.vonMangoldt n := rfl

theorem pratt_label_sum_divisor_floor (N : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Finset.Icc 1 N,∑ d∈n.divisors,f d) =
    ∑ d∈Finset.Icc 1 N,((N/d:ℕ):ℝ)*f d := by
  let I := Finset.Icc 1 N
  have H := pratt_marked_divisor_reindex N f (fun _=>1) (fun _=>1)
  simp only [mul_one,prattMarkedCoefficient] at H
  rw [←H,Finset.sum_filter]
  rw [Finset.sum_product (f:=fun z : ℕ×ℕ=>if z.1*z.2≤N then f z.1 else 0)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_filter]
  have hd₀ : 0<d := (Finset.mem_Icc.mp hd).1
  have E : (I.filter fun v=>d*v≤N)=Finset.Icc 1 (N/d) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Icc,I,Nat.le_div_iff_mul_le hd₀]
    have H : v≤d*v := Nat.le_mul_of_pos_left _ hd₀
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨h₁,by simpa [Nat.mul_comm] using h₃⟩
    · rintro ⟨h₁,h₂⟩
      have HH : d*v≤N := by simpa [Nat.mul_comm] using h₂
      exact ⟨⟨h₁,H.trans HH⟩,HH⟩
  rw [E]
  change (∑ _a∈Finset.Icc 1 (N/d),f d)=_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

/-- The exact factorial identity, applied to the supplement's literal Λ. -/
theorem pratt_label_von_mangoldt_factorial (N : ℕ) :
    (∑ d∈Finset.Icc 1 N,((N/d:ℕ):ℝ)*prattLabelVonMangoldt d)=Real.log (N.factorial:ℝ) := by
  rw [←pratt_label_sum_divisor_floor]
  simp_rw [pratt_label_von_mangoldt_exact,ArithmeticFunction.vonMangoldt_sum]
  rw [←Real.log_prod _ _ (fun n hn=>by
    have h : 0<n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast h.ne'),←Nat.cast_prod]
  congr 2
  rw [show Finset.Icc 1 N=Finset.Ico 1 (N+1) by ext j; simp [Nat.lt_succ_iff]]
  exact Finset.prod_Ico_id_eq_factorial N

#print axioms pratt_label_von_mangoldt_factorial
end
end Pratt
