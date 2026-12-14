import Suite.PrattV40QuantitativeActualFixedClockEmbedded
import Suite.PrattV40QuantitativeUniformClockConstants
import Suite.PrattV40QuantitativeClockLossExponents

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Uniform true-history upper tail for almost every test passing
on any prescribed residue clock, without independent trials. -/
theorem actual_fixed_clock_most_pass_uniform (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    ∃ θ c : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < c ∧
      ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (l h r : ℕ)
      (start : Pratt.PrattFKLState P) (test : List ℕ → Prop),
      0 < l → 4*l ≤ h → r < l →
      (∀ b, (∑' t : SmoothHistory P hP l b,
        if test (smoothHistoryWord hP l b t)
        then smoothHistoryWeight hP l b t else 0) ≤ ENNReal.ofReal (1-δ)) →
      (∑' t : SmoothHistory P hP h start,
        if (1-θ)*((h-r)/l:ℕ) ≤ (((Finset.range ((h-r)/l)).filter (fun i => test
          (((smoothHistoryWord hP h start t).drop (r+i*l)).take l))).card:ℝ)
        then smoothHistoryWeight hP h start t else 0) ≤
          ENNReal.ofReal (Real.exp (-(c*(h:ℝ)/l))) := by
  obtain ⟨θ,c,hθ,hθ2,hc,H⟩ := actual_uniform_many_admissible_exponential δ hδ0 hδ
  refine ⟨θ,c/2,hθ,hθ2,by positivity,?_⟩
  intro P hP l h r start test hl hh hr ht
  let n := (h-r)/l
  let k := ⌈(1-θ)*(n:ℝ)⌉₊
  have hfit : r+n*l ≤ h := by
    have Hmul : n*l ≤ h-r := Nat.div_mul_le_self _ _
    omega
  have htail := actual_fixed_clock_count_embedded hP l n k r h start test
    (ENNReal.ofReal (Real.exp (-c*n))) hfit (fun b =>
      H P hP l (fun q t => test (smoothHistoryWord hP l q t)) ht n k b (Nat.le_ceil _))
  have hExp := interval_clock_loss_reexpressed h l c n (by exact_mod_cast hl) hc.le
    (literal_clock_count_lower_simple h l r hl hr hh)
  have hs : -(c/2)*(h:ℝ)/l = -(c/2*(h:ℝ)/l) := by ring
  rw [hs] at hExp
  refine (le_trans ?_ htail).trans (ENNReal.ofReal_le_ofReal hExp)
  apply ENNReal.tsum_le_tsum
  intro t
  split_ifs with hp hq hq
  · exact le_rfl
  · exact (hq ((Nat.ceil_le).mpr hp)).elim
  · exact zero_le _
  · exact le_rfl

#print axioms actual_fixed_clock_most_pass_uniform
end
end QuantitativePratt
