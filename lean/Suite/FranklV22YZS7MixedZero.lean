import Suite.FranklV22YZS7ProjectedCells
import Suite.FranklV22YZS7Ledger
import Suite.FranklV22YZE2SimpleDebit
import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZS7Ray80
open FranklV22YZS7Ledger FranklV22YZE2SimpleDebit FranklV22YZAdaptiveSecondTier
def tileSupport (p : PlaneTile) : ℚ×ℚ :=
  p.weights.foldl (fun (a,b) (j,w) =>
    if j=0 then (a+w,b+w) else
      let z := officialParams[j-1]!
      (a+w*rdir1 z/sqrtU (1-p.left),b+w*rdir2 z)) (0,0)

def mixedLowCheck (j : ℕ) (p : PlaneTile) : Bool :=
  let a := tileSupport p |>.1
  intervalCheck (projectedCell (rdir1 ((j:ℚ)/80)) (rdir2 ((j:ℚ)/80)) a p.lam (p.cl-p.margin/4)) 28 0.05 0.993

def mixedHighCheck (j : ℕ) (p : PlaneTile) : Bool :=
  let b := tileSupport p |>.2
  intervalCheck (projectedCell (rdir1 ((j:ℚ)/80)) (rdir2 ((j:ℚ)/80)) b p.lam (max 0 p.ch-p.margin/4)) 28 0.993 0.9999999

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem genuine_last_zero_ray_tile : let (j,p) := officialMixed.head!; let p := p.getLastD ⟨0,0,0,0,0,0,[]⟩;
  mixedLowCheck j p ∧ mixedHighCheck j p := by native_decide
#print axioms genuine_last_zero_ray_tile
end FranklV22YZS7Ray80
