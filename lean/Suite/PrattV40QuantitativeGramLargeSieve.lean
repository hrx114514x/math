import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate

/-- Weighted finite Schur bound for the Gram quadratic form. -/
theorem schur_real_bound {I : Type*} (F : Finset I) (a : I → ℝ) (w : I → I → ℝ) (D : ℝ)
    (hw : ∀ i ∈ F, ∀ j ∈ F, 0 ≤ w i j)
    (hrow : ∀ i ∈ F, ∑ j ∈ F, w i j ≤ D)
    (hcol : ∀ j ∈ F, ∑ i ∈ F, w i j ≤ D) :
    (∑ i ∈ F, ∑ j ∈ F, a i * a j * w i j) ≤ D * ∑ i ∈ F, a i^2 := by
  have hloc (i : I) (hi : i ∈ F) (j : I) (hj : j ∈ F) :
      (2 * (a i * a j * w i j)) ≤ a i^2*w i j + a j^2*w i j := by
    have h := mul_le_mul_of_nonneg_right (show 2*a i*a j ≤ a i^2+a j^2 by
      nlinarith [sq_nonneg (a i-a j)]) (hw i hi j hj)
    linarith only [h]
  have hR : (∑ i ∈ F, ∑ j ∈ F, a i^2*w i j) ≤ D * ∑ i ∈ F, a i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
  have hC : (∑ i ∈ F, ∑ j ∈ F, a j^2*w i j) ≤ D * ∑ i ∈ F, a i^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hcol i hi) (sq_nonneg _)
  have hh := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hloc i hi j hj))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  simp only [← Finset.mul_sum] at hR
  linarith

/-- Squared ℓ² norm of a finite adjoint action bounded by absolute
row and column sums of the Gram matrix. -/
theorem adjoint_gram_energy_bound {I J : Type*} (F : Finset I) (S : Finset J)
    (A : J → I → ℂ) (y : I → ℂ) (D : ℝ)
    (hrow : ∀ i ∈ F, ∑ l ∈ F, ‖∑ j ∈ S, conj (A j i) * A j l‖ ≤ D)
    (hcol : ∀ l ∈ F, ∑ i ∈ F, ‖∑ j ∈ S, conj (A j i) * A j l‖ ≤ D) :
    (∑ j ∈ S, ‖∑ i ∈ F, y i * conj (A j i)‖^2) ≤ D * ∑ i ∈ F, ‖y i‖^2 := by
  let G := fun i l => ∑ j ∈ S, conj (A j i) * A j l
  have hard :
      (∑ j ∈ S, ↑(‖∑ i ∈ F, y i * conj (A j i)‖^2) : ℂ) =
        ∑ i ∈ F, ∑ l ∈ F, y i * conj (y l) * G i l := by
    have aux (j : J) : (↑(‖∑ i ∈ F, y i * conj (A j i)‖^2) : ℂ) =
        ∑ i ∈ F, ∑ l ∈ F, (y i * conj (y l)) * (conj (A j i) * A j l) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul (starRingEnd ℂ)]
      simp only [Complex.conj_conj]
      ring
    simp_rw [aux]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)
  have hRe := congrArg Complex.re hard
  simp only [Complex.re_sum, Complex.ofReal_re] at hRe
  rw [hRe]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun l _ => Complex.re_le_norm (y i * conj (y l) * G i l))))
  simp only [norm_mul, Complex.norm_conj]
  exact schur_real_bound F (fun i => ‖y i‖) (fun i l => ‖G i l‖) D
    (fun _ _ _ _ => norm_nonneg _) hrow hcol

/-- Finite complex row bound via the absolute row/column sums of the Gram
matrix. This is the algebraic part of an elementary additive large sieve. -/
theorem gram_row_fourier_bound {I J : Type*} (F : Finset I) (S : Finset J)
    (A : J → I → ℂ) (x : J → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hrow : ∀ i ∈ F, ∑ l ∈ F, ‖∑ j ∈ S, conj (A j i) * A j l‖ ≤ D)
    (hcol : ∀ l ∈ F, ∑ i ∈ F, ‖∑ j ∈ S, conj (A j i) * A j l‖ ≤ D) :
    (∑ i ∈ F, ‖∑ j ∈ S, x j * A j i‖^2) ≤ D * ∑ j ∈ S, ‖x j‖^2 := by
  let y := fun i => ∑ j ∈ S, x j * A j i
  let z := fun j => ∑ i ∈ F, y i * conj (A j i)
  let Y := ∑ i ∈ F, ‖y i‖^2
  let X := ∑ j ∈ S, ‖x j‖^2
  let Z := ∑ j ∈ S, ‖z j‖^2
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hZY : Z ≤ D * Y := adjoint_gram_energy_bound F S A y D hrow hcol
  have hAdj : (∑ i ∈ F, (↑(‖y i‖^2) : ℂ)) = ∑ j ∈ S, x j * conj (z j) := by
    calc
      _ = ∑ i ∈ F, (∑ j ∈ S, x j * A j i) * conj (y i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
      _ = ∑ j ∈ S, x j * conj (z j) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [z, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul (starRingEnd ℂ)]
        simp only [Complex.conj_conj]
        ring
  have hReal := congrArg Complex.re hAdj
  simp only [Complex.re_sum, Complex.ofReal_re] at hReal
  have hL : Y ≤ ∑ j ∈ S, ‖x j‖ * ‖z j‖ := by
    rw [show Y = _ from hReal]
    exact Finset.sum_le_sum (fun j _ => by
      simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm (x j*conj (z j)))
  have hSq := (pow_le_pow_left₀ hY0 hL 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖x j‖) (fun j => ‖z j‖))
  have hSq' : Y^2 ≤ X * (D * Y) := hSq.trans (mul_le_mul_of_nonneg_left hZY hX0)
  change Y ≤ D*X
  rcases hY0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hD hX0
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [hSq']

#print axioms gram_row_fourier_bound

#print axioms schur_real_bound
#print axioms adjoint_gram_energy_bound
end QuantitativePratt
