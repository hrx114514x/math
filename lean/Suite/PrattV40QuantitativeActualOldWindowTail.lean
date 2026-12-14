import Suite.PrattV40QuantitativeClockRareWitness
import Suite.PrattV40QuantitativeActualFixedClockRare
import Suite.PrattV40QuantitativeClockLossExponents
import Suite.PrattV40QuantitativeActualStageCountableUnion
import Suite.PrattV40QuantitativeOldDeficiencyWindowsLong

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem actual_old_window_deficient_clock_union {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l h : ℕ) (start : Pratt.PrattFKLState P)
    (test : List ℕ → Prop) (A θ : ℝ)
    (hl : 0 < l) (hh : 4*l ≤ h) (hA : 0 < A) (hθ : 0 < θ)
    (hAθ : 1 ≤ 25*θ*A) (hL : 100*A^2 ≤ l)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if test (smoothHistoryWord hP l b t) then smoothHistoryWeight hP l b t else 0) ≤
        ENNReal.ofReal (Real.exp (-((l:ℝ)/A)))) :
    (∑' t : SmoothHistory P hP h start,
      if θ*h ≤ (((Finset.range (h-l+1)).filter (fun a => test
        (((smoothHistoryWord hP h start t).drop a).take l))).card:ℝ)
      then smoothHistoryWeight hP h start t else 0) ≤
        ENNReal.ofReal (l*Real.exp (-(θ/8)*h/A)) := by
  let T := SmoothHistory P hP h start
  let w := smoothHistoryWeight hP h start
  let pred (t : T) (a : ℕ) := test (((smoothHistoryWord hP h start t).drop a).take l)
  let E (t : T) := θ*h ≤ (((Finset.range (h-l+1)).filter (pred t)).card:ℝ)
  let C (r : ℕ) (t : T) := θ*((h-r)/l:ℕ) ≤
    (((Finset.range ((h-r)/l)).filter (fun i => pred t (r+i*l))).card:ℝ)
  have hCover : ∀ t, E t → ∃ r ∈ Finset.range l,C r t := by
    intro t ht
    obtain ⟨r,hr,H⟩ := source_clock_rare_witness h l hl (by omega) (pred t) θ hθ.le ht
    exact ⟨r,Finset.mem_range.mpr hr,H⟩
  have hd := source_rare_clock_exponential_requirement A θ l hA hθ hAθ hL
  let d : ℝ := l/(2*A)
  change 0 < d ∧ Real.exp (-d) ≤ θ*d/2 at hd
  have hGood' : ∀ b, (∑' t : SmoothHistory P hP l b,
      if test (smoothHistoryWord hP l b t) then smoothHistoryWeight hP l b t else 0) ≤
        ENNReal.ofReal (Real.exp (-2*d)) := by
    intro b
    have he : -2*d = -((l:ℝ)/A) := by dsimp [d]; ring
    rw [he]
    exact hGood b
  have hClock : ∀ r ∈ Finset.range l, (∑' t,if C r t then w t else 0) ≤
      ENNReal.ofReal (Real.exp (-(θ/8)*h/A)) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    let N := (h-r)/l
    have Hmul : N*l ≤ h-r := Nat.div_mul_le_self _ _
    have hfit : r+N*l ≤ h := by omega
    have htail := actual_fixed_clock_rare_fraction hP l N r h start test d θ
      hd.1 hθ hd.2 hfit hGood'
    have hlower := literal_clock_count_lower_simple h l r hl hr' hh
    have he := rare_clock_loss_reexpressed h l A θ N (by exact_mod_cast hl) hA hθ.le hlower
    exact htail.trans (ENNReal.ofReal_le_ofReal he)
  have hu := countable_weighted_finite_union (Finset.range l) w E C hCover
  refine hu.trans ((Finset.sum_le_sum hClock).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]

#print axioms actual_old_window_deficient_clock_union
end
end QuantitativePratt
