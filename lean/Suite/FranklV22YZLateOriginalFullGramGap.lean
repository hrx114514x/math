import Suite.FranklV22YZLatePairTailSeries
namespace FranklV22YZLateOriginalFullGramGap
open Real Set Finset Filter
open scoped Topology BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateSizeBiasedTwoPoint (site shiftedCoef size_biased_pair_limit)
open FranklV22ShiftEntropySeries (coef_nonneg)

noncomputable def gramGap (x y : ℝ) := 2*A0 (x*y)-A0 (x*x)-A0 (y*y)
noncomputable def gramPart (x y : ℝ) (n : ℕ) :=
  ∑ i∈range n,shiftedCoef i*(y^i-x^i)^2

theorem gramPart_tendsto {x y : ℝ} (X : x∈Set.Ioc (0:ℝ) 1) (Y : y∈Set.Ioc (0:ℝ) 1) :
    Tendsto (gramPart x y) atTop (𝓝 (gramGap x y)) := by
  have H := (((size_biased_pair_limit X Y).const_mul (2:ℝ)).sub
    (size_biased_pair_limit X X)).sub (size_biased_pair_limit Y Y)
  convert H using 1
  ext n
  unfold gramPart
  change (∑ i∈range n,shiftedCoef i*(y^i-x^i)^2) =
    2*(site x+site y-(∑ i∈range n,shiftedCoef i*(x*y)^i))-
      (site x+site x-(∑ i∈range n,shiftedCoef i*(x*x)^i))-
      (site y+site y-(∑ i∈range n,shiftedCoef i*(y*y)^i))
  rw [show 2*(site x+site y-(∑ i∈range n,shiftedCoef i*(x*y)^i))-
      (site x+site x-(∑ i∈range n,shiftedCoef i*(x*x)^i))-
      (site y+site y-(∑ i∈range n,shiftedCoef i*(y*y)^i))=
      (∑ i∈range n,shiftedCoef i*(x*x)^i)+(∑ i∈range n,shiftedCoef i*(y*y)^i)-
      2*(∑ i∈range n,shiftedCoef i*(x*y)^i) by ring]
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow]
  ring

theorem actual_full_gap_from_nearest_edges {x a b y : ℝ}
    (X : x∈Set.Ioc (0:ℝ) 1) (A : a∈Set.Ioc (0:ℝ) 1)
    (B : b∈Set.Ioc (0:ℝ) 1) (Y : y∈Set.Ioc (0:ℝ) 1)
    (xa : x≤a) (ab : a≤b) (byy : b≤y) :
    gramGap a b≤gramGap x y := by
  refine le_of_tendsto_of_tendsto (gramPart_tendsto A B) (gramPart_tendsto X Y)
    (Eventually.of_forall fun n=>?_ )
  apply sum_le_sum
  intro i _
  have L := pow_le_pow_left₀ A.1.le ab i
  have R := sub_le_sub (pow_le_pow_left₀ B.1.le byy i) (pow_le_pow_left₀ X.1.le xa i)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr L) R 2) (coef_nonneg _)

end FranklV22YZLateOriginalFullGramGap
#print axioms FranklV22YZLateOriginalFullGramGap.actual_full_gap_from_nearest_edges
