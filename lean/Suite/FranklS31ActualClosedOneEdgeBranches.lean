import Suite.FranklS31ActualClosedOneEdge

namespace FranklS31ActualClosedOneEdge
theorem all_seven_exact_one_branch_checks (j : Fin 7) : checkBranchOne j=true := by
  revert j
  native_decide
end FranklS31ActualClosedOneEdge
#print axioms FranklS31ActualClosedOneEdge.all_seven_exact_one_branch_checks
