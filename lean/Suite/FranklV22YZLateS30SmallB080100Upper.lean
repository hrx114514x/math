import Suite.FranklV22YZLateS30SmallUpperB081175Y940955
import Suite.FranklV22YZLateS30SmallUpperB08089Y955970
import Suite.FranklV22YZLateS30SmallUpperB089091Y955970
import Suite.FranklV22YZLateS30SmallUpperB09110Y955970
import Suite.FranklV22YZLateAllowance136B080100Y970985Dy
import Suite.FranklV22YZLateAllowance136B080100Y985990Dy
import Suite.FranklV22YZLateS30SmallB080100Y990995LogDy
import Suite.FranklV22YZLateS30SmallB080100Y995999LogDy
import Suite.FranklV22YZLateS30SmallTopB080100Closed
namespace FranklV22YZLateS30SmallB080100Upper
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_small_B_upper {q x y w : ℝ}
    (HQ : Holds qBandB q)
    (HX : x∈Icc (0.08:ℝ) 0.10)
    (HY : y∈Icc (0.94:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have ⟨xl,xh⟩ := HX
  have ⟨yl,yh⟩ := HY
  by_cases h955 : y≤0.955
  · exact FranklV22YZLateS30SmallUpperB081175Y940955.actual_small_upper_B
      ⟨xl,by linarith⟩ ⟨yl,h955⟩ HQ W FIT
  by_cases h970 : y≤0.97
  · have hY : y∈Icc (0.955:ℝ) 0.97 := ⟨le_of_not_ge h955,h970⟩
    by_cases h089 : x≤0.089
    · exact FranklV22YZLateS30SmallUpperB08089Y955970.actual_small_upper_B ⟨xl,h089⟩ hY HQ W FIT
    by_cases h091 : x≤0.091
    · exact FranklV22YZLateS30SmallUpperB089091Y955970.actual_small_upper_B
        ⟨le_of_not_ge h089,h091⟩ hY HQ W FIT
    · exact FranklV22YZLateS30SmallUpperB09110Y955970.actual_small_upper_B
        ⟨le_of_not_ge h091,xh⟩ hY HQ W FIT
  by_cases h985 : y≤0.985
  · apply FranklV22YZLateAllowance136B080100Y970985Dy.actual_B_paid_080100_970985 HQ _ _ FIT
    · simpa only [Holds,FranklV22YZLateAllowance136B080100Y970985Dy.X,Rat.cast_ofScientific] using HX
    · norm_num [Holds,FranklV22YZLateAllowance136B080100Y970985Dy.Y]
      constructor <;> linarith
  by_cases h990 : y≤0.990
  · apply FranklV22YZLateAllowance136B080100Y985990Dy.actual_B_paid_080100_985990 HQ _ _ FIT
    · simpa only [Holds,FranklV22YZLateAllowance136B080100Y985990Dy.X,Rat.cast_ofScientific] using HX
    · norm_num [Holds,FranklV22YZLateAllowance136B080100Y985990Dy.Y]
      constructor <;> linarith
  by_cases h995 : y≤0.995
  · apply FranklV22YZLateS30SmallB080100Y990995LogDy.actual_small_B_990_to_995 HQ _ _ FIT
    · simpa only [Holds,FranklV22YZLateS30SmallB080100Y990995LogDy.X,Rat.cast_ofScientific] using HX
    · norm_num [Holds,FranklV22YZLateS30SmallB080100Y990995LogDy.Y]
      constructor <;> linarith
  by_cases h999 : y≤0.999
  · apply FranklV22YZLateS30SmallB080100Y995999LogDy.actual_small_B_995_to_999 HQ _ _ FIT
    · simpa only [Holds,FranklV22YZLateS30SmallB080100Y995999LogDy.X,Rat.cast_ofScientific] using HX
    · norm_num [Holds,FranklV22YZLateS30SmallB080100Y995999LogDy.Y]
      constructor <;> linarith
  change 0 < genuinePaidPair profileB x y w
  apply FranklV22YZLateS30SmallTopB080100Closed.actual_small_B_closed_high_tail HQ _ _ FIT
  · simpa only [Holds,FranklV22YZLateS30SmallTopB080100Closed.xTop,Rat.cast_ofScientific] using HX
  · simpa only [Holds,FranklV22YZLateAllowance136HighEdgeNumerics.highEdge,
      Rat.cast_ofScientific,Rat.cast_one] using
      (show y∈Icc (0.999:ℝ) 1 from ⟨le_of_not_ge h999,yh⟩)

end FranklV22YZLateS30SmallB080100Upper
#print axioms FranklV22YZLateS30SmallB080100Upper.actual_small_B_upper
