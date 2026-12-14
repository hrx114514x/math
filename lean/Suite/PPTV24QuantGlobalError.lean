import Suite.PPTV24QuantCrossGram
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q : Type} [Fintype Q]

theorem quant_re_sum_cross_is_square (s : Q→ℂ) :
    (∑ q,∑ r,(s q*star (s r)).re)=‖∑ q,s q‖^2 := by
  have E : (∑ q,s q)*star (∑ q,s q)=∑ q,∑ r,s q*star (s r) := by
    rw [star_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have H := congrArg Complex.re E.symm
  simp only [Complex.re_sum] at H
  rw [H,Complex.star_def,Complex.mul_conj]
  simp [Complex.sq_norm]

theorem quant_global_from_local_cross (cost : Q→Q→ℝ) (s : Q→ℂ) (A B : ℝ)
    (C : Q→Q→ℝ) (h : ∀ q r, (s q*star (s r)).re-C q r*A*B≤cost q r) :
    -(∑ q,∑ r,C q r)*A*B ≤ ∑ q,∑ r,cost q r := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => Finset.sum_le_sum (s:=Finset.univ) (fun r _=>h q r))
  simp only [Finset.sum_sub_distrib,←Finset.sum_mul,quant_re_sum_cross_is_square] at le
  linarith only [le,sq_nonneg (‖∑ q,s q‖)]

#print axioms quant_global_from_local_cross
end
end LeanSuite.PPTSlot
