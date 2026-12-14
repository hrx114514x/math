import Suite.FranklV22YZLateS30Row2LowerStripBase
import Suite.FranklV22YZLateS30Outer001Row2AdaptiveComponents

namespace FranklV22YZLateS30Row2LowerStrips
open Set FranklV22YZIntervals
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt highX rectCheck rectCheck_sound)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Row2LastTwoCompactInterior (lowerY)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem exists_actual_strip {i : ℕ} {y : ℝ} (H : Holds (lowerY i) y) :
    ∃ j : Fin 4,Holds (stripY i j) y := by
  by_cases A : y≤0.875
  · refine ⟨0,?_⟩
    exact ⟨by simpa [stripY,lowerY] using H.1, by simpa [stripY] using A⟩
  · by_cases B : y≤0.9
    · refine ⟨1,?_⟩
      constructor
      · simpa [stripY] using (le_of_lt (lt_of_not_ge A))
      · simpa [stripY] using B
    · by_cases C : y≤0.945
      · refine ⟨2,?_⟩
        constructor
        · simpa [stripY] using (le_of_lt (lt_of_not_ge B))
        · simpa [stripY] using C
      · refine ⟨3,?_⟩
        constructor
        · simpa [stripY] using (le_of_lt (lt_of_not_ge C))
        · simpa [stripY,lowerY] using H.2

theorem actual_lower_from_strips {i : ℕ} {r : Row}
    (BR : buildAt i=some r) (OK : ∀ j : Fin 4,stripCheck i j=true)
    {q u y w : ℝ} (HQ : Holds (qCell i) q) (XX : Holds (highX i) u)
    (YY : Holds (lowerY i) y) (U0 : u∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 u+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair (reprice r 0.012) u y w := by
  obtain ⟨j,J⟩ := exists_actual_strip YY
  have R : rectCheck (reprice r 0.012) (qCell i) (highX i) (stripY i j) 0 17=true := by
    simpa [stripCheck,BR] using OK j
  simpa only [Rat.cast_zero] using rectCheck_sound 17 HQ XX J U0 Y0 W F R

end FranklV22YZLateS30Row2LowerStrips
#print axioms FranklV22YZLateS30Row2LowerStrips.actual_lower_from_strips
