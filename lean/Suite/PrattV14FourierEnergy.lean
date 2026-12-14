import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 650000

theorem finite_stdChar_orthogonality (d : ℕ) [NeZero d] (t : ZMod d) :
    (∑ b : ZMod d, ZMod.stdAddChar (t*b)) = if t=0 then (d:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card,nsmul_eq_mul]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)

theorem conj_stdChar {d : ℕ} [NeZero d] (t : ZMod d) :
    conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

def weightedResidueFourier {d : ℕ} [NeZero d] (S : Finset ℕ) (w : ℕ → ℂ) (a : ZMod d) : ℂ :=
  ∑ m∈S,w m*ZMod.stdAddChar (a*(m:ZMod d))

/-- Orthogonality for a weighted integer interval. The true complex
    phases survive exactly on congruent pairs. -/
theorem weightedResidueFourier_exact (d : ℕ) [NeZero d] (S : Finset ℕ) (w : ℕ→ℂ) :
    (∑ a : ZMod d, weightedResidueFourier S w a * conj (weightedResidueFourier S w a)) =
      ∑ m∈S,∑ n∈S, if (m:ZMod d)=(n:ZMod d) then (w m*conj (w n))*(d:ℂ) else 0 := by
  classical
  have HS (m n : ℕ) :
      (∑ a : ZMod d, (w m*ZMod.stdAddChar (a*(m:ZMod d))) *
          conj (w n*ZMod.stdAddChar (a*(n:ZMod d)))) =
        if (m:ZMod d)=(n:ZMod d) then (w m*conj (w n))*(d:ℂ) else 0 := by
    calc
      _ = ∑ a : ZMod d, (w m*conj (w n))*
          ZMod.stdAddChar (((m:ZMod d)-(n:ZMod d))*a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul (starRingEnd ℂ) (w n),conj_stdChar,show ((m:ZMod d)-(n:ZMod d))*a =
          a*(m:ZMod d)+(-(a*(n:ZMod d))) by ring,AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [← Finset.mul_sum,finite_stdChar_orthogonality]
        simp only [sub_eq_zero]
        split_ifs <;> simp
  have HE (a : ZMod d) :
    weightedResidueFourier S w a * conj (weightedResidueFourier S w a) =
      ∑ m∈S, ∑ n∈S, (w m*ZMod.stdAddChar (a*(m:ZMod d))) *
          conj (w n*ZMod.stdAddChar (a*(n:ZMod d))) := by
    unfold weightedResidueFourier
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
  simp_rw [HE]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun n _ => HS m n)

/-- Correct real second moment, upper-bounded by congruent-pair count,
    whenever individual phases have norm at most one. -/
theorem weightedResidueFourier_energy_le (d : ℕ) [NeZero d] (S : Finset ℕ) (w : ℕ→ℂ)
    (hw : ∀ m∈S,‖w m‖≤1) :
    (∑ a : ZMod d, ‖weightedResidueFourier S w a‖^2) ≤
      (d:ℝ)*(∑ m∈S,∑ n∈S, if n≡m [MOD d] then (1:ℝ) else 0) := by
  have HE := congrArg Complex.re (weightedResidueFourier_exact d S w)
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at HE
  rw [HE,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases H : (m:ZMod d)=(n:ZMod d)
  · have HM := ((ZMod.eq_iff_modEq_nat d).mp H).symm
    have Hphase : ((w m*conj (w n))*(d:ℂ)).re = (d:ℝ)*(w m*conj (w n)).re := by
      rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,mul_comm]
    simp only [if_pos H,if_pos HM,Hphase,mul_one]
    have Hle : (w m*conj (w n)).re ≤ 1 := by
      calc
        _ ≤ ‖w m*conj (w n)‖ := Complex.re_le_norm _
        _ ≤ 1 := by
          rw [norm_mul,Complex.norm_conj]
          simpa using (mul_le_mul (hw m hm) (hw n hn) (norm_nonneg _) (show (0:ℝ)≤1 by norm_num))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Hle (show (0:ℝ)≤d by positivity)
  · have HN : ¬ n≡m [MOD d] := fun HM => H ((ZMod.eq_iff_modEq_nat d).mpr HM.symm)
    simp [H,HN]

#print axioms weightedResidueFourier_exact
#print axioms weightedResidueFourier_energy_le
end
end Pratt
