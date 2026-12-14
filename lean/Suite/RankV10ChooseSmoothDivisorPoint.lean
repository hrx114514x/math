import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace PPTRank
open MvPolynomial

/-- Choose a genuine complex point of the prime divisor avoiding both
the forbidden kernel-coordinate zero and the chosen gradient zero.
Neither non-vanishing is substituted as an evaluation assumption. -/
theorem prime_hypersurface_has_point_avoiding_kernel_and_gradient
    {ι : Type*} [Finite ι]
    (p b : MvPolynomial ι ℂ) (pr : Prime p) (j : ι)
    (hb : ¬p ∣ b) (hgrad : ¬p ∣ pderiv j p) :
    ∃ a : ι → ℂ, eval a p=0 ∧ eval a b≠0 ∧ eval a (pderiv j p)≠0 := by
  let I : Ideal (MvPolynomial ι ℂ) := Ideal.span {p}
  haveI : I.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have avoid : b*pderiv j p ∉ I := by
    intro h
    exact (pr.dvd_or_dvd (Ideal.mem_span_singleton.mp h)).elim hb hgrad
  have hV : b*pderiv j p ∉ vanishingIdeal (zeroLocus I) := by
    rwa [vanishingIdeal_zeroLocus_eq_radical, (inferInstance : I.IsPrime).radical]
  rw [mem_vanishingIdeal_iff] at hV
  push_neg at hV
  obtain ⟨a,ha,hn⟩ := hV
  have g : eval a b * eval a (pderiv j p) ≠ 0 := by
    rwa [eval_mul] at hn
  exact ⟨a,ha p (Ideal.subset_span (Set.mem_singleton _)),
    fun e => g (by rw [e,zero_mul]), fun e => g (by rw [e,mul_zero])⟩

end PPTRank

#print axioms PPTRank.prime_hypersurface_has_point_avoiding_kernel_and_gradient
