import Suite.FranklV22YZB22K5LowerAllQ
import Suite.FranklV22YZB22K5ActualContactWhole
import Suite.FranklV22YZB22K5UpperCurvatureQ700To725
import Suite.FranklV22YZB22K5UpperCurvatureQ725To750
import Suite.FranklV22YZB22K5UpperCurvatureQ750To775
import Suite.FranklV22YZB22K5UpperCurvatureQ775To800

namespace FranklV22YZB22K5ActualAllFitTo70
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem actual_upper_all_fit_curvature_to_70 {p q : ℝ}
    (Q : q ∈ Icc (0.700:ℝ) 0.800) (P : p ∈ Icc (q^2) 0.70) :
    GH5 q p ≤ G sourceS q p := by
  by_cases A : q ≤ (0.725:ℝ)
  · exact FranklV22YZB22K5UpperCurvatureQ700To725.actual_K5_upper_curvature_band ⟨Q.1,A⟩ P
  by_cases B : q ≤ (0.750:ℝ)
  · exact FranklV22YZB22K5UpperCurvatureQ725To750.actual_K5_upper_curvature_band ⟨le_of_not_ge A,B⟩ P
  by_cases C : q ≤ (0.775:ℝ)
  · exact FranklV22YZB22K5UpperCurvatureQ750To775.actual_K5_upper_curvature_band ⟨le_of_not_ge B,C⟩ P
  exact FranklV22YZB22K5UpperCurvatureQ775To800.actual_K5_upper_curvature_band ⟨le_of_not_ge C,Q.2⟩ P

theorem actual_K5_all_fit_to_70 {p q : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 0.70) :
    GH5 q p≤G sourceS q p := by
  by_cases L : p<q^2-0.055
  · exact (FranklV22YZB22K5LowerAllQ.actual_K5_whole_fit_lower_region Q P.1 L).le
  by_cases H : p≤q^2
  · have U : p≤q^2+0.055 := by linarith only [H]
    exact FranklV22YZB22K5ActualContactWhole.original_K5_full_contact Q ⟨le_of_not_gt L,U⟩
  exact actual_upper_all_fit_curvature_to_70 Q ⟨le_of_not_ge H,P.2⟩
end FranklV22YZB22K5ActualAllFitTo70
#print axioms FranklV22YZB22K5ActualAllFitTo70.actual_K5_all_fit_to_70
