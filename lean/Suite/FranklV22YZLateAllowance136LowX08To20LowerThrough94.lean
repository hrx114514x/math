import Suite.FranklV22YZLateAllowance136LowX08To10LowerTo90
import Suite.FranklV22YZLateAllowance136LowX10To135LowerTo90
import Suite.FranklV22YZLateAllowance136LowX135To16LowerTo90
import Suite.FranklV22YZLateAllowance136LowX16To18LowerTo90
import Suite.FranklV22YZLateAllowance136LowX18To20LowerTo90
import Suite.FranklV22YZLateAllowance136Central08ToQ

namespace FranklV22YZLateAllowance136LowX08To20LowerThrough94
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeX : QInterval := ⟨0.08,0.20⟩

private theorem split_x {x : ℝ} (X : Holds wholeX x) :
    x∈Icc (0.08:ℝ) 0.10 ∨
      x∈Icc (0.10:ℝ) 0.135 ∨
      x∈Icc (0.135:ℝ) 0.16 ∨
      x∈Icc (0.16:ℝ) 0.18 ∨
      x∈Icc (0.18:ℝ) 0.20 := by
  have H : x∈Icc (0.08:ℝ) 0.20 := by
    simpa only [Holds,wholeX,Rat.cast_ofScientific] using X
  by_cases P : x≤(0.10:ℝ)
  · exact Or.inl ⟨H.1,P⟩
  by_cases Q : x≤(0.135:ℝ)
  · exact Or.inr (Or.inl ⟨(lt_of_not_ge P).le,Q⟩)
  by_cases R : x≤(0.16:ℝ)
  · exact Or.inr (Or.inr (Or.inl ⟨(lt_of_not_ge Q).le,R⟩))
  by_cases T : x≤(0.18:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(lt_of_not_ge R).le,T⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge T).le,H.2⟩)))

private theorem piece0 {x : ℝ} (hx : x∈Icc (0.08:ℝ) 0.10) :
    Holds FranklV22YZLateAllowance136LowX08To10LowerTo88PaidEnds.lowerX x := by
  simpa only [Holds,FranklV22YZLateAllowance136LowX08To10LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using hx

private theorem piece1 {x : ℝ} (hx : x∈Icc (0.10:ℝ) 0.135) :
    Holds FranklV22YZLateAllowance136LowX10To135LowerTo88PaidEnds.lowerX x := by
  simpa only [Holds,FranklV22YZLateAllowance136LowX10To135LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using hx

private theorem piece2 {x : ℝ} (hx : x∈Icc (0.135:ℝ) 0.16) :
    Holds FranklV22YZLateAllowance136LowX135To16LowerTo88PaidEnds.lowerX x := by
  simpa only [Holds,FranklV22YZLateAllowance136LowX135To16LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using hx

private theorem piece3 {x : ℝ} (hx : x∈Icc (0.16:ℝ) 0.18) :
    Holds FranklV22YZLateAllowance136LowX16To18LowerTo88PaidEnds.lowerX x := by
  simpa only [Holds,FranklV22YZLateAllowance136LowX16To18LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using hx

private theorem piece4 {x : ℝ} (hx : x∈Icc (0.18:ℝ) 0.20) :
    Holds FranklV22YZLateAllowance136LowX18To20LowerTo88PaidEnds.lowerX x := by
  simpa only [Holds,FranklV22YZLateAllowance136LowX18To20LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using hx

private theorem lowY_A {q y : ℝ} (Q : Holds qBandA q) (L : q≤y) (U : y≤(0.90:ℝ)) :
    Holds (⟨0.85,0.90⟩:QInterval) y := by
  exact ⟨Q.1.trans L,by simpa only [Rat.cast_ofScientific] using U⟩

private theorem lowY_B {q y : ℝ} (Q : Holds qBandB q) (L : q≤y) (U : y≤(0.90:ℝ)) :
    Holds (⟨0.856,0.90⟩:QInterval) y := by
  exact ⟨Q.1.trans L,by simpa only [Rat.cast_ofScientific] using U⟩

theorem actual_136_A_low_x08to20_q_through90 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeX x) (L : q≤y) (U : y≤(0.90:ℝ))
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  have Y := lowY_A Q L U
  rcases split_x X with H|H|H|H|H
  · exact FranklV22YZLateAllowance136LowX08To10LowerTo90.actual_136_A_low08to10_lower_through90 Q (piece0 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX10To135LowerTo90.actual_136_A_low10to135_lower_through90 Q (piece1 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX135To16LowerTo90.actual_136_A_low135to16_lower_through90 Q (piece2 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX16To18LowerTo90.actual_136_A_low16to18_lower_through90 Q (piece3 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX18To20LowerTo90.actual_136_A_low18to20_lower_through90 Q (piece4 H) Y W Fit

theorem actual_136_B_low_x08to20_q_through90 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeX x) (L : q≤y) (U : y≤(0.90:ℝ))
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  have Y := lowY_B Q L U
  rcases split_x X with H|H|H|H|H
  · exact FranklV22YZLateAllowance136LowX08To10LowerTo90.actual_136_B_low08to10_lower_through90 Q (piece0 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX10To135LowerTo90.actual_136_B_low10to135_lower_through90 Q (piece1 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX135To16LowerTo90.actual_136_B_low135to16_lower_through90 Q (piece2 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX16To18LowerTo90.actual_136_B_low16to18_lower_through90 Q (piece3 H) Y W Fit
  · exact FranklV22YZLateAllowance136LowX18To20LowerTo90.actual_136_B_low18to20_lower_through90 Q (piece4 H) Y W Fit

theorem actual_136_A_low_x08to20_q_through94 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeX x) (L : q≤y) (U : y≤(0.94:ℝ))
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases H : y≤(0.90:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0005).trans (actual_136_A_low_x08to20_q_through90 Q X L H W Fit)
  · have X' : (0.08:ℝ)≤x ∧ x≤(0.20:ℝ) := by
      simpa only [Holds,wholeX,Rat.cast_ofScientific] using X
    have XY : x≤y := by linarith only [X'.2,lt_of_not_ge H]
    exact FranklV22YZLateAllowance136Central08ToQ.actual_136_A_central_08_to_fitted_q
      Q X'.1 XY ⟨(lt_of_not_ge H).le,U⟩ W Fit

theorem actual_136_B_low_x08to20_q_through94 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeX x) (L : q≤y) (U : y≤(0.94:ℝ))
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases H : y≤(0.90:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0005).trans (actual_136_B_low_x08to20_q_through90 Q X L H W Fit)
  · have X' : (0.08:ℝ)≤x ∧ x≤(0.20:ℝ) := by
      simpa only [Holds,wholeX,Rat.cast_ofScientific] using X
    have XY : x≤y := by linarith only [X'.2,lt_of_not_ge H]
    exact FranklV22YZLateAllowance136Central08ToQ.actual_136_B_central_08_to_fitted_q
      Q X'.1 XY ⟨(lt_of_not_ge H).le,U⟩ W Fit

end FranklV22YZLateAllowance136LowX08To20LowerThrough94
#print axioms FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_A_low_x08to20_q_through90
#print axioms FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_A_low_x08to20_q_through94
#print axioms FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_B_low_x08to20_q_through90
#print axioms FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_B_low_x08to20_q_through94

