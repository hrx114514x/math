import Suite.PPTV22TraceDominates
import Suite.PPTV15FormBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

theorem psd_diagonal_nonneg (X : M) (p : X.PosSemidef) (i : A) : 0≤(X i i).re := by
  rw [← diagonal_form_single X i]
  exact (Complex.nonneg_iff.mp (p.2 _)).1

theorem psd_diagonal_le_trace (X : M) (p : X.PosSemidef) (i : A) : (X i i).re≤X.trace.re := by
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum]
  exact Finset.single_le_sum (fun j _ => psd_diagonal_nonneg X p j) (Finset.mem_univ i)

theorem psd_entry_le_trace (X : M) (p : X.PosSemidef) (i j : A) : ‖X i j‖≤X.trace.re := by
  let E := p.sqrt
  have eq : Eᴴ*E=X := by
    rw [(show Eᴴ=E from p.posSemidef_sqrt.isHermitian)]
    exact p.sqrt_mul_self
  have dg (a : A) : (X a a).re=∑ k,‖E k a‖^2 := by
    nth_rw 1 [← eq]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.star_def]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have row (a : A) : ∑ k,‖E k a‖^2≤X.trace.re := by rw [← dg]; exact psd_diagonal_le_trace X p a
  have e (a b : A) : X a b=∑ k,star (E k a)*E k b := by
    rw [← eq]
    rfl
  calc
    _ ≤ ∑ k,‖E k i‖*‖E k j‖ := by
      rw [e]
      simpa only [norm_mul,norm_star] using norm_sum_le _ (fun k => star (E k i)*E k j)
    _ ≤ ∑ k,(‖E k i‖^2+‖E k j‖^2)/2 :=
      Finset.sum_le_sum (fun k _ => by nlinarith [sq_nonneg (‖E k i‖-‖E k j‖)])
    _ ≤ _ := by simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]; linarith [row i,row j]

#print axioms psd_entry_le_trace
end
end LeanSuite.PPTSlot
