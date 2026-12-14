import Suite.Glue55ExtremeData

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def UQ : Matrix A25 A9 ℚ := UZ.map (Int.castRingHom ℚ)
def KQ : Matrix A16 A25 ℚ := KZ.map (Int.castRingHom ℚ)

theorem supported_XQ : (UQ * WQ) * X = X := by
  ext i j
  exact (show ∀ i j : A25, ((UQ * WQ) * X) i j = X i j from by native_decide) i j

theorem kernel_XPQ : KQ * XP = 0 := by
  ext i j
  exact (show ∀ i : A16, ∀ j : A25, (KQ * XP) i j = 0 from by native_decide) i j

theorem anchor_XQ : (WQ * X * WQᵀ) 0 0 = 1/25 := by native_decide

theorem diag_XQ : X 0 0 = 25 := by native_decide

end LeanSuite.Glue55
