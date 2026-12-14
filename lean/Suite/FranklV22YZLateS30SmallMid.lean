import Suite.FranklV22YZLateS30SmallMidA100135
import Suite.FranklV22YZLateS30SmallMidA090100
import Suite.FranklV22YZLateS30SmallMidA080090
import Suite.FranklV22YZLateS30SmallMidB100135
import Suite.FranklV22YZLateS30SmallMidB090100
import Suite.FranklV22YZLateS30SmallMidB080090
namespace FranklV22YZLateS30SmallMid
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_small_mid_A_all {x y q w : ℝ}
    (HX : x∈Icc (0.08:ℝ) 0.135) (HY : y∈Icc (0.90:ℝ) 0.94)
    (HQ : Holds qBandA q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileA x y w := by
  by_cases h1 : x≤(0.09:ℝ)
  · exact FranklV22YZLateS30SmallXSliceA080090.actual_small_mid_A ⟨HX.1,h1⟩ HY HQ W FIT
  · by_cases h2 : x≤(0.10:ℝ)
    · exact FranklV22YZLateS30SmallXSliceA090100.actual_small_mid_A
        ⟨(lt_of_not_ge h1).le,h2⟩ HY HQ W FIT
    · exact FranklV22YZLateS30SmallXSlice.actual_small_mid_A
        ⟨(lt_of_not_ge h2).le,HX.2⟩ HY HQ W FIT

theorem actual_small_mid_B_all {x y q w : ℝ}
    (HX : x∈Icc (0.08:ℝ) 0.135) (HY : y∈Icc (0.90:ℝ) 0.94)
    (HQ : Holds qBandB q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases h1 : x≤(0.09:ℝ)
  · exact FranklV22YZLateS30SmallXSliceB080090.actual_small_mid_B ⟨HX.1,h1⟩ HY HQ W FIT
  · by_cases h2 : x≤(0.10:ℝ)
    · exact FranklV22YZLateS30SmallXSliceB090100.actual_small_mid_B
        ⟨(lt_of_not_ge h1).le,h2⟩ HY HQ W FIT
    · exact FranklV22YZLateS30SmallXSliceB.actual_small_mid_B
        ⟨(lt_of_not_ge h2).le,HX.2⟩ HY HQ W FIT
end FranklV22YZLateS30SmallMid
#print axioms FranklV22YZLateS30SmallMid.actual_small_mid_A_all
#print axioms FranklV22YZLateS30SmallMid.actual_small_mid_B_all

