import Suite.FranklV22YZB23K6MomentTail
import Suite.FranklV22YZB23K6TailRatio
import Suite.FranklV22YZB18SlopePrice
namespace FranklV22YZB23K6ActualMomentTail
open Real Set
open FranklV22YZB18LiteralIdentity (M)
open FranklV22YZEarlyRawTransfer (sourceA sourceA_nonneg sourceS sourceT sourceν sourceΓ)
open FranklV22YZB18SlopePrice (numeric_sourceA)
open FranklV22YZLateS30RawAccount (originalB)
open FranklV22YZB23K6Moment (b component2)
open FranklV22YZB23K6MomentTail (r tail_below_one_twentieth)
open FranklV22YZB23K6TailRatio (actual_K6_tail_ratio)
theorem actual_M : 0≤M ∧ M≤10 := by
  have U := numeric_sourceA
  have L := sourceA_nonneg
  unfold M originalB sourceT sourceν sourceΓ sourceS
  norm_num
  constructor <;> linarith only [L,U]
theorem actual_K6_v2_tail {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|≤0.012) :
    Summable (fun n : ℕ => b q (n+23)*(component2 (n+24) q x)^2) ∧
      (∑' n : ℕ, b q (n+23)*(component2 (n+24) q x)^2) < 0.05 := by
  obtain ⟨A,B⟩ := abs_le.mp X
  have Q' : q∈Icc (0:ℝ) r := by unfold r; exact ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have X' : x∈Icc (0:ℝ) r := by unfold r; exact ⟨by linarith [Q.1],by linarith [Q.2]⟩
  exact tail_below_one_twentieth Q' X' (actual_K6_tail_ratio Q X) actual_M.1 actual_M.2
end FranklV22YZB23K6ActualMomentTail
#print axioms FranklV22YZB23K6ActualMomentTail.actual_K6_v2_tail

