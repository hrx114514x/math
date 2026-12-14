import Suite.FranklV22YZB22K5HighTailEntropy
import Suite.FranklV22YZB22K5HighTailConstants
namespace FranklV22YZB22K5HighTailWhole
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB22K5HighTailEntropy (actual_K5_high_tail_with_constants)
open FranklV22YZB22K5HighTailConstants (actual_high_tail_constants)

theorem actual_K5_high_tail_all_fit {p q : ℝ}
    (P : p ∈ Icc (0.997:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p < G sourceS q p := by
  obtain ⟨L,F,S⟩ := actual_high_tail_constants Q
  exact actual_K5_high_tail_with_constants P Q L F S
end FranklV22YZB22K5HighTailWhole
#print axioms FranklV22YZB22K5HighTailWhole.actual_K5_high_tail_all_fit
