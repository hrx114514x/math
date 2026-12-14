import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open scoped Matrix BigOperators
namespace PPTRank
open Matrix
set_option maxHeartbeats 1200000

/-- A nonzero trace-zero Hermitian matrix has a negative direction with
at most two nonzero coordinates. No spectral theorem is needed:
if no diagonal is negative, every diagonal is zero and a single
off-diagonal nonzero gives the required two-coordinate test. -/
theorem trace_zero_hermitian_negative_two_coordinate {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (ht : A.trace = 0) (hne : A ≠ 0) :
    ∃ x : n → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re < 0 := by
  classical
  by_cases hex : ∃ i, (A i i).re < 0
  · obtain ⟨i,hi⟩ := hex
    refine ⟨Pi.single i 1, ?_⟩
    simpa only [← Pi.single_star, star_one, mulVec_single_one, single_dotProduct, one_mul]
      using hi
  have hpos (i : n) : 0 ≤ (A i i).re :=
    le_of_not_gt fun h => hex ⟨i,h⟩
  have hs : ∑ i, (A i i).re = 0 := by
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re ht
  have hd (i : n) : A i i = 0 := by
    have hle : (A i i).re ≤ 0 := hs ▸
      (Finset.single_le_sum (s := Finset.univ) (f := fun i => (A i i).re)
        (fun k _ => hpos k) (Finset.mem_univ i))
    rw [← hA.coe_re_apply_self i]
    change ((A i i).re : ℂ) = 0
    rw [le_antisymm hle (hpos i), Complex.ofReal_zero]
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hne
    ext i j
    exact not_ne_iff.mp (fun hz => hall ⟨i,j,hz⟩)
  let z := A i j
  have hz : z ≠ 0 := hij
  have hzi : A j i = star z := by
    rw [← hA.eq]
    rfl
  let x : n → ℂ := Pi.single i (-z) + Pi.single j 1
  refine ⟨x, ?_⟩
  have he : star x ⬝ᵥ (A *ᵥ x) = -2 * (Complex.normSq z : ℂ) := by
    dsimp only [x]
    simp only [star_add, ← Pi.single_star, star_neg, star_one, Matrix.mulVec_add,
      Matrix.mulVec_single, add_dotProduct, dotProduct_add, single_dotProduct, mul_one, one_mul,
      hd, zero_mul, mul_zero, add_zero, zero_add, hzi]
    change -star z * (A i i * -z) + A j i * -z +
      (-star z * (A i j * 1) + A j j * 1) = -2 * (Complex.normSq z : ℂ)
    rw [hd i, hd j, hzi, show A i j = z by rfl]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one]
    calc
      star z * -z + -star z * z =
        -2 * (star z * z) := by ring
      _ = -2 * (Complex.normSq z : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [he]
  simpa [Complex.mul_re] using hz

/-- Each genuinely nonnormal external block contributes an actual strict
negative direction to the projected Gram comparison. -/
theorem nonnormal_negative_matrix_test {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (hn : Mᴴ * M ≠ M * Mᴴ) :
    ∃ x : n → ℂ, (star x ⬝ᵥ ((Mᴴ * M - M * Mᴴ) *ᵥ x)).re < 0 := by
  have hh : (Mᴴ * M).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self Mᴴ
  exact trace_zero_hermitian_negative_two_coordinate _
    (hh.sub (Matrix.isHermitian_mul_conjTranspose_self M))
    (by rw [Matrix.trace_sub, Matrix.trace_mul_comm Mᴴ M, sub_self]) (sub_ne_zero.mpr hn)

#print axioms trace_zero_hermitian_negative_two_coordinate
#print axioms nonnormal_negative_matrix_test
end PPTRank
