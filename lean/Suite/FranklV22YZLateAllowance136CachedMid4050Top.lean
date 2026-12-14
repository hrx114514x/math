import Suite.FranklV22YZLateAllowance136CachedMid4050TopA
import Suite.FranklV22YZLateAllowance136CachedMid4050TopB

namespace FranklV22YZLateAllowance136CachedMid4050Top
abbrev midX := FranklV22YZLateAllowance136CachedMid4050TopSound.midX
abbrev aboveY := FranklV22YZLateAllowance136CachedMid4050TopSound.aboveY
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_mid4050_topA {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds midX x) (Y : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w :=
  FranklV22YZLateAllowance136CachedMid4050TopA.actual_136_mid4050_topA Q X Y W F
#print axioms actual_136_mid4050_topA

theorem actual_136_mid4050_topB {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds midX x) (Y : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w :=
  FranklV22YZLateAllowance136CachedMid4050TopB.actual_136_mid4050_topB Q X Y W F
#print axioms actual_136_mid4050_topB
end FranklV22YZLateAllowance136CachedMid4050Top
