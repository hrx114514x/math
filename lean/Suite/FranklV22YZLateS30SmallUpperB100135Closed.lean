import Suite.FranklV22YZLateS30SmallUpperB1175135Y940955
import Suite.FranklV22YZLateS30SmallUpperB1175135Y955985
import Suite.FranklV22YZLateS30SmallUpperB1175135Y985999
import Suite.FranklV22YZLateS30SmallUpperB081175Y940955
import Suite.FranklV22YZLateS30SmallUpperB101175Y955970
import Suite.FranklV22YZLateS30SmallUpperB101175Y970985
import Suite.FranklV22YZLateS30SmallUpperB101175Y985999
import Suite.FranklV22YZLateS30SmallTopB100135Closed
namespace FranklV22YZLateS30SmallUpperB100135Closed
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
private theorem actual_small_upper_B_right_all {x y q w : ℝ}
    (HX : x∈Icc (0.1175:ℝ) 0.135) (HY : y∈Icc (0.94:ℝ) 0.999)
    (HQ : Holds qBandB q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases h1 : y≤(0.955:ℝ)
  · exact FranklV22YZLateS30SmallUpperB1175135Y940955.actual_small_upper_B HX ⟨HY.1,h1⟩ HQ W FIT
  · by_cases h2 : y≤(0.985:ℝ)
    · exact FranklV22YZLateS30SmallUpperB1175135Y955985.actual_small_upper_B HX ⟨(lt_of_not_ge h1).le,h2⟩ HQ W FIT
    · exact FranklV22YZLateS30SmallUpperB1175135Y985999.actual_small_upper_B HX ⟨(lt_of_not_ge h2).le,HY.2⟩ HQ W FIT
open FranklV22YZLateAllowance136HighEdgeNumerics (highEdge)
theorem actual_small_upper_B_closed {x y q w : ℝ}
    (HX : x∈Icc (0.10:ℝ) 0.135) (HY : y∈Icc (0.94:ℝ) 1)
    (HQ : Holds qBandB q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases hY : y≤(0.999:ℝ)
  · by_cases hX : x≤(0.1175:ℝ)
    · have X : x∈Icc (0.10:ℝ) 0.1175 := ⟨HX.1,hX⟩
      by_cases h1 : y≤(0.955:ℝ)
      · exact FranklV22YZLateS30SmallUpperB081175Y940955.actual_small_upper_B
          ⟨(by norm_num : (0.08:ℝ)≤0.10).trans HX.1,hX⟩ ⟨HY.1,h1⟩ HQ W FIT
      · by_cases h2 : y≤(0.97:ℝ)
        · exact FranklV22YZLateS30SmallUpperB101175Y955970.actual_small_upper_B X
            ⟨(lt_of_not_ge h1).le,h2⟩ HQ W FIT
        · by_cases h3 : y≤(0.985:ℝ)
          · exact FranklV22YZLateS30SmallUpperB101175Y970985.actual_small_upper_B X
              ⟨(lt_of_not_ge h2).le,h3⟩ HQ W FIT
          · exact FranklV22YZLateS30SmallUpperB101175Y985999.actual_small_upper_B X
              ⟨(lt_of_not_ge h3).le,hY⟩ HQ W FIT
    · exact actual_small_upper_B_right_all ⟨(lt_of_not_ge hX).le,HX.2⟩ ⟨HY.1,hY⟩ HQ W FIT
  · have Y : Holds highEdge y := by
      simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.999:ℝ) 1 from ⟨(lt_of_not_ge hY).le,HY.2⟩)
    have X : Holds FranklV22YZLateS30SmallTopBNumerics.xTop x := by
      simpa only [Holds,FranklV22YZLateS30SmallTopBNumerics.xTop,Rat.cast_ofScientific] using HX
    exact FranklV22YZLateS30SmallTopBNumerics.actual_small_B_closed_high_tail HQ X Y FIT
end FranklV22YZLateS30SmallUpperB100135Closed
#print axioms FranklV22YZLateS30SmallUpperB100135Closed.actual_small_upper_B_closed

