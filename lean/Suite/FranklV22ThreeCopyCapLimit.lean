import Suite.FranklV22ThreeCopyFlagArithmetic
import Suite.FranklV22ThreeCopyContinuity

namespace FranklV22ThreeCopyCapLimit
open Filter Real FranklV22ThreeCopyFlagArithmetic
open scoped Topology

/-- Entropy continuity loss from a vanishing average repair fraction
actually tends to zero, rather than leaving an unspecified rate premise. -/
theorem repair_error_vanish {e : ℕ→ℝ} (he : Tendsto e atTop (𝓝 0)) (N : ℝ) :
    Tendsto (fun n => binEntropy (e n)+e n*log N) atTop (𝓝 0) := by
  have h1 := binEntropy_continuous.continuousAt.tendsto.comp he
  have h2 := he.mul (tendsto_const_nhds (x:=log N))
  simpa only [Function.comp_apply,binEntropy_zero,zero_mul,add_zero] using h1.add h2

/-- Exact arity-envelope transfer from an actual sequence of capped
comparisons and the averaged repair upper bound, when the error vanishes. -/
theorem absolute_cap_transfer {a H M : ℝ} {e : ℕ→ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (lo : ∀ n : ℕ, (1+g)*a*H≤ M+e n) :
    (1+g)*a*H≤M := by
  have hu := (tendsto_const_nhds (x:=M)).add he
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (show Tendsto (fun n => M+e n) atTop (𝓝 M) by simpa using hu)
  exact Eventually.of_forall lo

end FranklV22ThreeCopyCapLimit
#print axioms FranklV22ThreeCopyCapLimit.repair_error_vanish
