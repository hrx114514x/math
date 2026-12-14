import Suite.FranklV22YZS7NormalizedCells
namespace FranklV22YZS7LazyReplay
open FranklV22YZS7Ledger FranklV22YZAdaptiveSecondTier FranklV22ShiftRatEntropy
open FranklV22YZE2SimpleDebit
open FranklV22YZS7NormalizedCells
open FranklV22YZS7Ray80 (t om atmin atmax)
structure Geometry where
  diag : ℚ
  proj : ℚ
  res : ℚ
  entropyRoot : ℚ
  entropy : ℚ
  okay : Bool

def prepare (q r : ℚ) : Geometry :=
  let m := (q+r)/2
  let d := sqrtU (max 0 (xDHi q))
  let v := xPHi q/sqrtL atmin
  let R := sqrtU (max 0 (xDHi m-(xPLo m)^2/atmax))
  let Γ := sqrtL (max 0 (Hlo (r^2)))
  let L := sqrtL (1-r^2)
  ⟨d/q,v/q,R/m+(r-q)/(2*L),Γ/r,Hlo r/r,
  decide (0<q ∧ q<r ∧ r<1 ∧ valid q ∧ valid (q^2) ∧ valid (q*t) ∧
    valid m ∧ valid (m^2) ∧ valid (m*t) ∧ valid r ∧ valid (r^2) ∧
    0<sqrtL atmin ∧ (sqrtL atmin)^2≤atmin ∧
    0≤d ∧ xDHi q≤d^2 ∧ 0≤R ∧ xDHi m-(xPLo m)^2/atmax≤R^2 ∧
    0≤Γ ∧ Γ^2≤max 0 (Hlo (r^2)) ∧ 0<L ∧ L^2≤1-r^2 ∧
    0<sqrtL om ∧ (sqrtL om)^2≤om)⟩

def checkPrice (a b A K Z : ℚ) (p : Geometry) : Bool :=
  let f := min p.diag (a*p.proj+b*p.res)
  let Y := A*p.entropyRoot+K*p.entropy+Z
  p.okay && decide (0≤a ∧ 0≤b ∧ 0≤A ∧ 0≤K ∧ 0≤Y ∧ f≤sqrtL om*Y)

theorem factored_price (a b A K Z q r : ℚ) :
    checkPrice a b A K Z (prepare q r) = normalizedCell a b A K Z q r := by
  apply Bool.eq_iff_iff.2
  simp only [checkPrice,prepare,normalizedCell,Bool.and_eq_true,decide_eq_true_eq]
  tauto

inductive Tree
  | leaf : Geometry → Tree
  | node : Geometry → Thunk Tree → Thunk Tree → Tree

def build : ℕ → ℚ → ℚ → Tree
  | 0, l, r => .leaf (prepare l r)
  | n+1, l, r => .node (prepare l r)
      (Thunk.mk (fun _ => build n l ((l+r)/2)))
      (Thunk.mk (fun _ => build n ((l+r)/2) r))

def run (f : Geometry → Bool) : ℕ → Tree → Bool
  | _, .leaf g => f g
  | 0, .node g _ _ => f g
  | n+1, .node g l r => if f g then true else run f n l.get && run f n r.get

theorem run_eq_intervalCheck (a b A K Z : ℚ) (n : ℕ) (l r : ℚ) :
    run (checkPrice a b A K Z) n (build n l r) =
      intervalCheck (normalizedCell a b A K Z) n l r := by
  induction n generalizing l r with
  | zero => simpa only [run,build,intervalCheck] using factored_price a b A K Z l r
  | succ n ih =>
    simp only [run,build,intervalCheck,Thunk.get,factored_price,ih]

def lowerCached (t : Tree) (j : ℕ) (p : PlaneTile) : Bool :=
  run (checkPrice (d₁ ((j:ℚ)/80)) (d₂ ((j:ℚ)/80))
    (tileSupport p).1 p.lam (p.cl-p.margin/4)) 28 t
def upperCached (t : Tree) (j : ℕ) (p : PlaneTile) : Bool :=
  run (checkPrice (d₁ ((j:ℚ)/80)) (d₂ ((j:ℚ)/80))
    (tileSupport p).2 p.lam (max 0 p.ch-p.margin/4)) 28 t
def mixedCached (ps : List (ℕ×List PlaneTile)) : Bool :=
  let low := build 28 0.05 0.993
  let high := build 28 0.993 0.9999999
  ps.all (fun (j,rows) => rows.all (fun p => lowerCached low j p && upperCached high j p))

theorem cached_matches_uncached (ps : List (ℕ×List PlaneTile)) :
    mixedCached ps=ps.all (fun (j,rows)=>rows.all (fun p=>lowerTile j p && upperTile j p)) := by
  simp only [mixedCached,lowerCached,upperCached,run_eq_intervalCheck,lowerTile,upperTile]
#print axioms cached_matches_uncached
end FranklV22YZS7LazyReplay
