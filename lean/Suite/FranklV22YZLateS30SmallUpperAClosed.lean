import Suite.FranklV22YZLateS30SmallUpperAJoined
import Suite.FranklV22YZLateS30SmallTopA080100Closed
import Suite.FranklV22YZLateS30SmallTopA1001175Closed
import Suite.FranklV22YZLateS30SmallTopA1175135Closed
namespace FranklV22YZLateS30SmallUpperAClosed
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136HighEdgeNumerics (highEdge)
open FranklV22YZEarlyTangent (A0)
theorem actual_small_upper_A_closed {x y q w : ℝ}
    (HX : x∈Icc (0.08:ℝ) 0.135) (HY : y∈Icc (0.94:ℝ) 1)
    (HQ : Holds qBandA q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileA x y w := by
  by_cases hY : y≤(0.999:ℝ)
  · exact FranklV22YZLateS30SmallUpperAJoined.actual_small_upper_A_all HX ⟨HY.1,hY⟩ HQ W FIT
  · have Y : Holds highEdge y := by
      simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.999:ℝ) 1 from ⟨(lt_of_not_ge hY).le,HY.2⟩)
    by_cases hX : x≤(0.10:ℝ)
    · have X : Holds FranklV22YZLateS30SmallTopALeftNumerics.xTop x := by
        simpa only [Holds,FranklV22YZLateS30SmallTopALeftNumerics.xTop,Rat.cast_ofScientific] using
          (show x∈Icc (0.08:ℝ) 0.10 from ⟨HX.1,hX⟩)
      exact FranklV22YZLateS30SmallTopALeftNumerics.actual_small_A_closed_high_tail HQ X Y FIT
    · by_cases hXM : x≤(0.1175:ℝ)
      · have X : Holds FranklV22YZLateS30SmallTopAMidNumerics.xTop x := by
          simpa only [Holds,FranklV22YZLateS30SmallTopAMidNumerics.xTop,Rat.cast_ofScientific] using
            (show x∈Icc (0.10:ℝ) 0.1175 from ⟨(lt_of_not_ge hX).le,hXM⟩)
        exact FranklV22YZLateS30SmallTopAMidNumerics.actual_small_A_closed_high_tail HQ X Y FIT
      · have X : Holds FranklV22YZLateS30SmallTopANumerics.xTop x := by
          simpa only [Holds,FranklV22YZLateS30SmallTopANumerics.xTop,Rat.cast_ofScientific] using
            (show x∈Icc (0.1175:ℝ) 0.135 from ⟨(lt_of_not_ge hXM).le,HX.2⟩)
        exact FranklV22YZLateS30SmallTopANumerics.actual_small_A_closed_high_tail HQ X Y FIT
end FranklV22YZLateS30SmallUpperAClosed
#print axioms FranklV22YZLateS30SmallUpperAClosed.actual_small_upper_A_closed
