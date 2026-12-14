import Suite.FranklV22YZLateS30SmallUpperA0801175Y940955
import Suite.FranklV22YZLateS30SmallUpperA0801175Y95596375
import Suite.FranklV22YZLateS30SmallUpperA080100Y963759725
import Suite.FranklV22YZLateS30SmallUpperA080100Y972598125
import Suite.FranklV22YZLateS30SmallUpperA080100Y98125985625
import Suite.FranklV22YZLateS30SmallUpperA080100Y985625990
import Suite.FranklV22YZLateS30SmallUpperA080100Y9909945
import Suite.FranklV22YZLateS30SmallUpperA080100Y994599675
import Suite.FranklV22YZLateS30SmallUpperA080100Y99675999
import Suite.FranklV22YZLateS30SmallUpperA1001175Y963759725
import Suite.FranklV22YZLateS30SmallUpperA1001175Y972598125
import Suite.FranklV22YZLateS30SmallUpperA1001175Y98125990
import Suite.FranklV22YZLateS30SmallUpperA1001175Y990999
import Suite.FranklV22YZLateS30SmallUpperA1175135Y940955
import Suite.FranklV22YZLateS30SmallUpperA1175135Y9559725
import Suite.FranklV22YZLateS30SmallUpperA1175135Y9725990
import Suite.FranklV22YZLateS30SmallUpperA1175135Y990999
namespace FranklV22YZLateS30SmallUpperAJoined
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_small_upper_A_all {x y q w : ℝ}
    (HX : x∈Icc (0.08:ℝ) 0.135) (HY : y∈Icc (0.94:ℝ) 0.999)
    (HQ : Holds qBandA q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileA x y w := by
  by_cases hX : x≤(0.1175:ℝ)
  · have X : x∈Icc (0.08:ℝ) 0.1175 := ⟨HX.1,hX⟩
    by_cases hY0 : y≤(0.96375:ℝ)
    · by_cases hY1 : y≤(0.955:ℝ)
      · exact FranklV22YZLateS30SmallUpperA0801175Y940955.actual_small_upper_A X ⟨HY.1,hY1⟩ HQ W FIT
      · exact FranklV22YZLateS30SmallUpperA0801175Y95596375.actual_small_upper_A X ⟨(lt_of_not_ge hY1).le,hY0⟩ HQ W FIT
    · have hYlow := (lt_of_not_ge hY0).le
      by_cases hXM : x≤(0.10:ℝ)
      · have Xc : x∈Icc (0.08:ℝ) 0.10 := ⟨HX.1,hXM⟩
        by_cases h1 : y≤(0.9725:ℝ)
        · exact FranklV22YZLateS30SmallUpperA080100Y963759725.actual_small_upper_A Xc ⟨hYlow,h1⟩ HQ W FIT
        · have hL1 := (lt_of_not_ge h1).le
          by_cases h2 : y≤(0.98125:ℝ)
          · exact FranklV22YZLateS30SmallUpperA080100Y972598125.actual_small_upper_A Xc ⟨hL1,h2⟩ HQ W FIT
          · have hL2 := (lt_of_not_ge h2).le
            by_cases h3 : y≤(0.985625:ℝ)
            · exact FranklV22YZLateS30SmallUpperA080100Y98125985625.actual_small_upper_A Xc ⟨hL2,h3⟩ HQ W FIT
            · have hL3 := (lt_of_not_ge h3).le
              by_cases h4 : y≤(0.99:ℝ)
              · exact FranklV22YZLateS30SmallUpperA080100Y985625990.actual_small_upper_A Xc ⟨hL3,h4⟩ HQ W FIT
              · have hL4 := (lt_of_not_ge h4).le
                by_cases h5 : y≤(0.9945:ℝ)
                · exact FranklV22YZLateS30SmallUpperA080100Y9909945.actual_small_upper_A Xc ⟨hL4,h5⟩ HQ W FIT
                · have hL5 := (lt_of_not_ge h5).le
                  by_cases h6 : y≤(0.99675:ℝ)
                  · exact FranklV22YZLateS30SmallUpperA080100Y994599675.actual_small_upper_A Xc ⟨hL5,h6⟩ HQ W FIT
                  · have hL6 := (lt_of_not_ge h6).le
                    exact FranklV22YZLateS30SmallUpperA080100Y99675999.actual_small_upper_A Xc ⟨hL6,HY.2⟩ HQ W FIT
      · have Xc : x∈Icc (0.10:ℝ) 0.1175 := ⟨(lt_of_not_ge hXM).le,hX⟩
        by_cases h1 : y≤(0.9725:ℝ)
        · exact FranklV22YZLateS30SmallUpperA1001175Y963759725.actual_small_upper_A Xc ⟨hYlow,h1⟩ HQ W FIT
        · have hL1 := (lt_of_not_ge h1).le
          by_cases h2 : y≤(0.98125:ℝ)
          · exact FranklV22YZLateS30SmallUpperA1001175Y972598125.actual_small_upper_A Xc ⟨hL1,h2⟩ HQ W FIT
          · have hL2 := (lt_of_not_ge h2).le
            by_cases h3 : y≤(0.99:ℝ)
            · exact FranklV22YZLateS30SmallUpperA1001175Y98125990.actual_small_upper_A Xc ⟨hL2,h3⟩ HQ W FIT
            · have hL3 := (lt_of_not_ge h3).le
              exact FranklV22YZLateS30SmallUpperA1001175Y990999.actual_small_upper_A Xc ⟨hL3,HY.2⟩ HQ W FIT
  · have Xc : x∈Icc (0.1175:ℝ) 0.135 := ⟨(lt_of_not_ge hX).le,HX.2⟩
    by_cases h1 : y≤(0.955:ℝ)
    · exact FranklV22YZLateS30SmallUpperA1175135Y940955.actual_small_upper_A Xc ⟨HY.1,h1⟩ HQ W FIT
    · have hL1 := (lt_of_not_ge h1).le
      by_cases h2 : y≤(0.9725:ℝ)
      · exact FranklV22YZLateS30SmallUpperA1175135Y9559725.actual_small_upper_A Xc ⟨hL1,h2⟩ HQ W FIT
      · have hL2 := (lt_of_not_ge h2).le
        by_cases h3 : y≤(0.99:ℝ)
        · exact FranklV22YZLateS30SmallUpperA1175135Y9725990.actual_small_upper_A Xc ⟨hL2,h3⟩ HQ W FIT
        · have hL3 := (lt_of_not_ge h3).le
          exact FranklV22YZLateS30SmallUpperA1175135Y990999.actual_small_upper_A Xc ⟨hL3,HY.2⟩ HQ W FIT

end FranklV22YZLateS30SmallUpperAJoined
#print axioms FranklV22YZLateS30SmallUpperAJoined.actual_small_upper_A_all

