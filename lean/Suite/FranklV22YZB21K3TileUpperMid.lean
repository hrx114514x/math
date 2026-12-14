import Suite.FranklV22YZB21K3PaidTiles
namespace FranklV22YZB21K3TileUpperMid
open Set FranklV22YZIntervals FranklV22YZB21K3PaidTiles
open FranklV22YZB21K3Compact (paidNumerator)
def mbox : QInterval := ⟨0.6112,0.640⟩
def qbox : QInterval := ⟨0.745,0.7875⟩
theorem cert : check 8 mbox qbox = true := by native_decide
theorem actual {m q : ℝ} (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.745:ℝ) 0.7875)
    (L : m≤q) : 0<paidNumerator m q := by
  have HU : Holds mbox m := by
    constructor
    · exact_mod_cast M.1
    · exact_mod_cast M.2
  have HQ : Holds qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  exact check_sound 8 _ _ cert HU HQ
    ⟨(by norm_num : (0.6112:ℝ)≤0.6112).trans M.1,M.2.trans (by norm_num)⟩
    ⟨(by norm_num : (0.629:ℝ)≤0.745).trans Q.1,Q.2.trans (by norm_num)⟩ L
end FranklV22YZB21K3TileUpperMid
#print axioms FranklV22YZB21K3TileUpperMid.actual
