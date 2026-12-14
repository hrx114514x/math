import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

theorem finite_fourier_cauchy {ι : Type*} (D : Finset ι) (g : ι → ℂ) :
    ‖∑ d ∈ D, g d‖^2 ≤ (D.card : ℝ) * ∑ d ∈ D, ‖g d‖^2 := by
  have hn : ‖∑ d ∈ D, g d‖ ≤ ∑ d ∈ D, ‖g d‖ := norm_sum_le D g
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq D (fun i => ‖g i‖) (fun _ => (1 : ℝ))
  calc
    _ ≤ (∑ d ∈ D, ‖g d‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := by simpa [mul_comm] using hsq

/-- Fixed-product part of the exact two-time Fourier energy computation.
The hypothesis `hLS` is the additive large-sieve inequality for each
suffix offset, applied to its scalar weights after shifting each phase
by a unimodular factor. -/
theorem fixed_product_fourier_bound {α : Type*} (A : Finset α)
    (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (f : ℕ → ℕ → ℝ) (g : ℕ → α → ℂ) (R K : ℝ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hKM : K ≤ 2 * (M : ℝ))
    (hf : ∀ d < N, ∀ c < M, 0 ≤ f d c ∧ f d c ≤ R / ((M : ℝ)*N))
    (hLS : ∀ d < N, (∑ a ∈ A, ‖g d a‖^2) ≤
      K * (∑ c ∈ Finset.range M, f d c^2)) :
    (∑ a ∈ A, ‖∑ d ∈ Finset.range N, g d a‖^2) ≤
      2 * R * ∑ d ∈ Finset.range N, ∑ c ∈ Finset.range M, f d c := by
  let C := Finset.range M
  let D := Finset.range N
  let Q := R / ((M : ℝ)*N)
  let S := ∑ d ∈ D, ∑ c ∈ C, f d c
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun d hd =>
    Finset.sum_nonneg (fun c hc => (hf d (Finset.mem_range.mp hd) c (Finset.mem_range.mp hc)).1))
  have hf2 (d : ℕ) (hd : d ∈ D) (c : ℕ) (hc : c ∈ C) : f d c^2 ≤ Q * f d c := by
    obtain ⟨hn, hh⟩ := hf d (Finset.mem_range.mp hd) c (Finset.mem_range.mp hc)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hh hn
  have hfactor : (N : ℝ) * K * Q ≤ 2 * R := by
    calc
      _ ≤ ((N : ℝ) * (2 * M)) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKM (by positivity)) hQ
      _ = _ := by
        dsimp [Q]
        have hn : (0 : ℝ) < N := by exact_mod_cast hN
        have hm : (0 : ℝ) < M := by exact_mod_cast hM
        field_simp <;> ring
  calc
    _ ≤ ∑ a ∈ A, (N : ℝ) * ∑ d ∈ D, ‖g d a‖ ^ 2 :=
      Finset.sum_le_sum (fun a _ => by simpa [D] using finite_fourier_cauchy D (fun d => g d a))
    _ = (N : ℝ) * ∑ d ∈ D, ∑ a ∈ A, ‖g d a‖ ^ 2 := by
      rw [Finset.mul_sum]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (N : ℝ) * ∑ d ∈ D, K * ∑ c ∈ C, f d c ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd => hLS d (Finset.mem_range.mp hd))) (by positivity)
    _ ≤ (N : ℝ) * ∑ d ∈ D, K * ∑ c ∈ C, Q * f d c :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hf2 d hd)) hK)) (by positivity)
    _ = ((N : ℝ) * K * Q) * S := by simp only [S, ← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hS

/-- Patch together product parts, charging their total masses only once.
In the source both the number of parts and R are bounded by n^(2ε). -/
theorem assemble_product_fourier_bound {α β : Type*} (A : Finset α) (J : Finset β)
    (g : β → α → ℂ) (mass : β → ℝ) (R : ℝ)
    (h : ∀ j ∈ J, (∑ a ∈ A, ‖g j a‖^2) ≤ 2*R*mass j) :
    (∑ a ∈ A, ‖∑ j ∈ J, g j a‖^2) ≤ (J.card : ℝ) * (2 * R) * ∑ j ∈ J, mass j := by
  calc
    _ ≤ ∑ a ∈ A, (J.card : ℝ) * ∑ j ∈ J, ‖g j a‖^2 :=
      Finset.sum_le_sum (fun a _ => finite_fourier_cauchy J (fun j => g j a))
    _ = (J.card : ℝ) * ∑ j ∈ J, ∑ a ∈ A, ‖g j a‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (J.card : ℝ) * ∑ j ∈ J, 2*R*mass j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

#print axioms assemble_product_fourier_bound

#print axioms finite_fourier_cauchy
#print axioms fixed_product_fourier_bound
end QuantitativePratt
