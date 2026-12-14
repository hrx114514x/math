import Suite.FranklS31OriginalDebitDifference
import Suite.FranklS31TightRowFour

namespace FranklS31OriginalDebitDifference
/-- Literal row 4 at the certified off-tile two-rate probe. There is
no caller supplied debit premise; the official strengthened floor
for this row is −.007, and this local box yields −.00432. -/
theorem actual_row_four_local_net (f : Nat→ℝ)
    (hf : ∀ i,(FranklS31TightRowFour.cover i).Holds (f i)) :
    -(0.00432:ℝ) ≤ FranklS31TightRowFour.stress.real f - exactDebit (0.2227384:ℝ) := by
  linarith only [FranklS31TightRowFour.row_four_lower f hf,actual_row_four_debit_upper]

end FranklS31OriginalDebitDifference
#print axioms FranklS31OriginalDebitDifference.actual_row_four_local_net
