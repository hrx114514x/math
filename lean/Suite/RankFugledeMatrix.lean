import Suite.RankNormalBlocks
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian

open scoped Matrix BigOperators
namespace PPTRank
open Matrix

/-- Zero Hilbert--Schmidt squared trace forces the entire matrix to zero. -/
theorem eq_zero_of_trace_adjoint_mul_self {n : Type*} [Fintype n] (C : Matrix n n ℂ)
    (hz : (Cᴴ*C).trace = 0) : C = 0 := by
  let f (i j : n) := (C j i).re^2 + (C j i).im^2
  have hi : ∑ i, ∑ j, f i j = 0 := by
    have hh := congrArg Complex.re hz
    change (Matrix.trace (Cᴴ * C)).re = (0:ℂ).re at hh
    rw [Matrix.trace, Complex.re_sum] at hh
    simpa only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, f, pow_two,
      neg_mul, sub_neg_eq_add] using hh
  have hf (i j : n) : 0 ≤ f i j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  ext j i
  have hab : f i j ≤ ∑ k, f i k :=
    Finset.single_le_sum (s := Finset.univ) (f := fun k => f i k)
      (fun k _ => hf i k) (Finset.mem_univ j)
  have hrow : (∑ k, f i k) ≤ ∑ l, ∑ k, f l k :=
    Finset.single_le_sum (s := Finset.univ) (f := fun l => ∑ k, f l k)
      (fun l _ => Finset.sum_nonneg fun k _ => hf l k) (Finset.mem_univ i)
  have hb : f i j ≤ 0 := by simpa only [hi] using hab.trans hrow
  have hz' : (C j i).re^2 + (C j i).im^2 ≤ 0 := hb
  have hre : (C j i).re = 0 := by nlinarith [sq_nonneg (C j i).im]
  have him : (C j i).im = 0 := by nlinarith [sq_nonneg (C j i).re]
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- Finite-dimensional Fuglede in the needed direction: commuting with
the adjoint of a normal matrix forces ordinary commutation. It uses
trace cyclicity and the vanishing Hilbert--Schmidt norm of the bracket. -/
theorem commute_of_commute_adjoint_of_normal {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hn : Aᴴ*A = A*Aᴴ) (hc : Aᴴ*B = B*Aᴴ) :
    A*B = B*A := by
  let K := A*B-B*A
  have hAK : Aᴴ*K = K*Aᴴ := by
    calc
      Aᴴ*K = (Aᴴ*A)*B-(Aᴴ*B)*A := by dsimp [K]; noncomm_ring
      _ = (A*Aᴴ)*B-(B*Aᴴ)*A := by rw [hn,hc]
      _ = A*(Aᴴ*B)-B*(Aᴴ*A) := by noncomm_ring
      _ = A*(B*Aᴴ)-B*(A*Aᴴ) := by rw [hc,hn]
      _ = K*Aᴴ := by dsimp [K]; noncomm_ring
  have hk : Kᴴ = Bᴴ*Aᴴ-Aᴴ*Bᴴ := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have htr : (Kᴴ*K).trace = 0 := by
    rw [hk, sub_mul, Matrix.trace_sub]
    calc
      _ = (Bᴴ*(Aᴴ*K)).trace - ((Aᴴ*Bᴴ)*K).trace := by rw [mul_assoc Bᴴ Aᴴ K]
      _ = (Bᴴ*(Aᴴ*K)).trace - (Bᴴ*(K*Aᴴ)).trace := by
        rw [mul_assoc Aᴴ Bᴴ K, Matrix.trace_mul_comm Aᴴ, mul_assoc Bᴴ K Aᴴ]
      _ = 0 := by rw [hAK,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_trace_adjoint_mul_self K htr)

#print axioms eq_zero_of_trace_adjoint_mul_self
#print axioms commute_of_commute_adjoint_of_normal
end PPTRank
