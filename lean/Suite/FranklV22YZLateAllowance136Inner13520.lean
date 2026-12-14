import Suite.FranklV22YZLateAllowance136SmoothA135165
import Suite.FranklV22YZLateAllowance136HingeA165166
import Suite.FranklV22YZLateAllowance136SmoothA166187
import Suite.FranklV22YZLateAllowance136HingeA187188
import Suite.FranklV22YZLateAllowance136SmoothA18820
import Suite.FranklV22YZLateAllowance136SmoothB135147
import Suite.FranklV22YZLateAllowance136HingeB147149
import Suite.FranklV22YZLateAllowance136SmoothB149170
import Suite.FranklV22YZLateAllowance136HingeB170171
import Suite.FranklV22YZLateAllowance136NearB171175
import Suite.FranklV22YZLateAllowance136SmoothB17520

namespace FranklV22YZLateAllowance136Inner13520
open Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def X : QInterval := ⟨0.135,0.20⟩
def Y : QInterval := ⟨0.90,0.94⟩

theorem actual_profileA_inner13520 {x y q w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds X x) (HY : Holds Y y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  have XX := HX
  norm_num [Holds,X,Rat.cast_ofScientific] at XX
  by_cases H0 : x ≤ (0.165:ℝ)
  · exact FranklV22YZLateAllowance136SmoothA135165.actual_profileA_smoothA135165_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothA135165.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H0]) HY W FIT
  by_cases H1 : x ≤ (0.166:ℝ)
  · exact FranklV22YZLateAllowance136HingeA165166.actual_profileA_hingeA165166_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136HingeA165166.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H0,H1]) HY W FIT
  by_cases H2 : x ≤ (0.187:ℝ)
  · exact FranklV22YZLateAllowance136SmoothA166187.actual_profileA_smoothA166187_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothA166187.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H1,H2]) HY W FIT
  by_cases H3 : x ≤ (0.188:ℝ)
  · exact FranklV22YZLateAllowance136HingeA187188.actual_profileA_hingeA187188_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136HingeA187188.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H2,H3]) HY W FIT
  exact FranklV22YZLateAllowance136SmoothA18820.actual_profileA_smoothA18820_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothA18820.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H3]) HY W FIT

theorem actual_profileB_inner13520 {x y q w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds X x) (HY : Holds Y y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have XX := HX
  norm_num [Holds,X,Rat.cast_ofScientific] at XX
  by_cases H0 : x ≤ (0.147:ℝ)
  · exact FranklV22YZLateAllowance136SmoothB135147.actual_profileB_smoothB135147_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothB135147.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H0]) HY W FIT
  by_cases H1 : x ≤ (0.149:ℝ)
  · exact FranklV22YZLateAllowance136HingeB147149.actual_profileB_hingeB147149_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136HingeB147149.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H0,H1]) HY W FIT
  by_cases H2 : x ≤ (0.17:ℝ)
  · exact FranklV22YZLateAllowance136SmoothB149170.actual_profileB_smoothB149170_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothB149170.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H1,H2]) HY W FIT
  by_cases H3 : x ≤ (0.171:ℝ)
  · exact FranklV22YZLateAllowance136HingeB170171.actual_profileB_hingeB170171_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136HingeB170171.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H2,H3]) HY W FIT
  by_cases H4 : x ≤ (0.175:ℝ)
  · exact FranklV22YZLateAllowance136NearB171175.actual_profileB_nearB171175_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136NearB171175.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H3,H4]) HY W FIT
  exact FranklV22YZLateAllowance136SmoothB17520.actual_profileB_smoothB17520_paired_fast HQ (by
      norm_num [Holds,FranklV22YZLateAllowance136SmoothB17520.lowerX,Rat.cast_ofScientific]
      constructor <;> linarith only [XX.1,XX.2,H4]) HY W FIT

#print axioms actual_profileA_inner13520
#print axioms actual_profileB_inner13520
end FranklV22YZLateAllowance136Inner13520
