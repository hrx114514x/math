import Suite.PrattV14FourierEnergy

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
set_option maxHeartbeats 900000

theorem finite_frame_parseval {α β : Type*} [DecidableEq α] (S : Finset α) (F : Finset β)
    (K : ℕ) (f : α → ℂ) (phase : β → α → ℂ)
    (H : ∀ x ∈ S, ∀ y ∈ S,
      (∑ a ∈ F, phase a x * conj (phase a y)) = if x = y then (K : ℂ) else 0) :
    (∑ a ∈ F, ‖∑ x ∈ S, f x * phase a x‖^2) =
      (K : ℝ) * ∑ x ∈ S, ‖f x‖^2 := by
  classical
  have L (a : β) : ((‖∑ x ∈ S, f x * phase a x‖^2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, (f x * conj (f y)) * (phase a x * conj (phase a y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul]
    ring
  have HQ :
      (∑ a ∈ F, (((‖∑ x ∈ S, f x * phase a x‖^2 : ℝ) : ℂ))) =
        ∑ x ∈ S, (f x * conj (f x)) * (K : ℂ) := by
    simp_rw [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
    calc
      _ = ∑ y ∈ S, (f x * conj (f y)) * (if x = y then (K : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [← Finset.mul_sum, H x hx y hy]
      _ = _ := by
        simp_rw [mul_ite, mul_zero]
        simp [hx]
  have HR := congrArg Complex.re HQ
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_conj', Complex.mul_re,
    Complex.natCast_im, Complex.natCast_re, mul_zero, sub_zero, ← Complex.ofReal_pow] at HR
  rw [Finset.mul_sum]
  simpa only [mul_comm] using HR

theorem zmod_single_parseval (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    (∑ a : ZMod p, ‖∑ x : ZMod p, f x * ZMod.stdAddChar (a*x)‖^2) =
      (p : ℝ) * ∑ x : ZMod p, ‖f x‖^2 := by
  apply finite_frame_parseval Finset.univ Finset.univ p f (fun a x => ZMod.stdAddChar (a*x))
  intro x _ y _
  have hh (a : ZMod p) : ZMod.stdAddChar (a*x) * conj (ZMod.stdAddChar (a*y)) =
      ZMod.stdAddChar ((x-y)*a) := by
    rw [Pratt.conj_stdChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [hh, Pratt.finite_stdChar_orthogonality, sub_eq_zero]

theorem zmod_pair_parseval (p q : ℕ) [NeZero p] [NeZero q]
    (f : ZMod p × ZMod q → ℂ) :
    (∑ a : ZMod p × ZMod q,
      ‖∑ x : ZMod p × ZMod q, f x * (ZMod.stdAddChar (a.1*x.1) *
        ZMod.stdAddChar (a.2*x.2))‖^2) =
      ((p*q : ℕ) : ℝ) * ∑ x : ZMod p × ZMod q, ‖f x‖^2 := by
  classical
  refine finite_frame_parseval (α := ZMod p × ZMod q) (β := ZMod p × ZMod q)
    Finset.univ Finset.univ (p*q) f
    (fun a x => ZMod.stdAddChar (a.1*x.1) * ZMod.stdAddChar (a.2*x.2)) ?_
  intro x _ y _
  have hh (a : ZMod p × ZMod q) :
      (ZMod.stdAddChar (a.1*x.1) * ZMod.stdAddChar (a.2*x.2)) *
        conj (ZMod.stdAddChar (a.1*y.1) * ZMod.stdAddChar (a.2*y.2)) =
      ZMod.stdAddChar ((x.1-y.1)*a.1) * ZMod.stdAddChar ((x.2-y.2)*a.2) := by
    rw [map_mul (starRingEnd ℂ), Pratt.conj_stdChar, Pratt.conj_stdChar,
      show (x.1-y.1)*a.1 = a.1*x.1 + -(a.1*y.1) by ring,
      show (x.2-y.2)*a.2 = a.2*x.2 + -(a.2*y.2) by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [hh]
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ a : ZMod p, ZMod.stdAddChar ((x.1-y.1)*a)) *
        (∑ b : ZMod q, ZMod.stdAddChar ((x.2-y.2)*b)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Pratt.finite_stdChar_orthogonality, Pratt.finite_stdChar_orthogonality]
      simp only [sub_eq_zero]
      by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1,h2,Prod.ext_iff]

#print axioms finite_frame_parseval
#print axioms zmod_single_parseval
#print axioms zmod_pair_parseval
end QuantitativePratt
