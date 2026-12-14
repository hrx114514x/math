import Suite.FranklV10MaskedInfoTheorem
import Suite.FranklV10MaskedInfoReading

namespace FranklV10MaskedInfoAdaptive
open Finset FranklV10MaskedWorld FranklV10MaskedInfoReading FranklV10MaskedInfoTheorem
noncomputable section
variable {U V : Type*}

/-- Any deterministic adaptive strategy that queries each coordinate
exactly once satisfies (8). The decoder required by the information
calculation is proved from the strategy, not part of its assumptions. -/
theorem arbitrary_adaptive_information_bound (X : Words U) (Y : Words V)
    (n : ℕ) (R : Adaptive X.bit n) :
    (∑ k∈range n,localReadMain X Y R.toReading k)-expectedDeficit X Y n≤outEntropy X Y n :=
  masked_information_theorem_three X Y n R.toReading

end
end FranklV10MaskedInfoAdaptive
#print axioms FranklV10MaskedInfoAdaptive.arbitrary_adaptive_information_bound
