import Suite.PPTActivationWitness
import Mathlib.Data.Complex.BigOperators

open scoped BigOperators
namespace PPTActivationSparse

variable {Q K F : Type*} [Fintype Q] [Fintype K] [Fintype F]

private theorem re_mul_star (z : ℂ) : (z*star z).re = ‖z‖^2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem sparse_gram_impossible [Nonempty Q] [Nonempty K]
    (u : Q → K → ℝ) (hu : ∀ q, (∑ k, u q k ^ 2) = 1)
    (z : F → Q → ℂ) (S : F → Finset Q)
    (hzero : ∀ f q, q ∉ S f → z f q = 0)
    (hsize : ∀ f, ((S f).card : ℝ) < (Fintype.card Q : ℝ) / Fintype.card K)
    (hgram : ∀ q r, (∑ f, z f q * star (z f r)) = ((∑ k, u q k * u r k)^2:ℝ)) :
    False := by
  classical
  let q := (Fintype.card Q : ℝ)
  let k := (Fintype.card K : ℝ)
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α:=K))
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=Q))
  let mass := fun f => ∑ v : Q, ‖z f v‖^2
  have hmass : (∑ f, mass f) = q := by
    calc
      _ = ∑ v : Q, ∑ f, ‖z f v‖^2 := Finset.sum_comm
      _ = ∑ _v : Q, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [← re_mul_star, ← Complex.re_sum, hgram, Complex.ofReal_re]
        have h : (∑ j, u v j*u v j) = 1 := by simpa only [pow_two] using hu v
        rw [h, one_pow]
      _ = q := by simp [q]
  have hpos : ∃ f, 0 < mass f := by
    by_cases he : ∃ f, 0 < mass f
    · exact he
    · have hf (f : F) : mass f ≤ 0 := le_of_not_gt fun h => he ⟨f,h⟩
      have hh : (∑ f, mass f) ≤ 0 := Finset.sum_nonpos (fun f _ => hf f)
      linarith
  have hsupport (f : F) : ‖∑ v, z f v‖^2 ≤ ((S f).card : ℝ) * mass f :=
    PPTActivationWitness.support_bound _ _ (hzero f)
  have hn (f : F) : 0 ≤ mass f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstrict : (∑ f, ‖∑ v, z f v‖^2) < (q/k)*q := by
    have hh : (∑ f, ‖∑ v, z f v‖^2) < (∑ f, (q/k) * mass f) := by
      obtain ⟨f,hf⟩ := hpos
      apply Finset.sum_lt_sum
      · exact fun i _ => (hsupport i).trans
          (mul_le_mul_of_nonneg_right (hsize i).le (hn i))
      · exact ⟨f,Finset.mem_univ _,(hsupport f).trans_lt
          (mul_lt_mul_of_pos_right (hsize f) hf)⟩
    rwa [← Finset.mul_sum, hmass] at hh
  have henergy : (∑ f, ‖∑ v, z f v‖^2) = ∑ q : Q, ∑ r : Q, (∑ j, u q j * u r j)^2 := by
    simp_rw [← re_mul_star, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Complex.re_sum, hgram, Complex.ofReal_re]
  have hlo := PPTActivationWitness.frame_bound u hu
  rw [← henergy] at hlo
  have htrans := mul_lt_mul_of_pos_left hstrict hk
  have hcancel : k * ((q/k)*q) = q^2 := by field_simp [hk.ne'] <;> ring
  exact (not_lt_of_ge hlo) (htrans.trans_eq hcancel)

#print axioms sparse_gram_impossible
end PPTActivationSparse
