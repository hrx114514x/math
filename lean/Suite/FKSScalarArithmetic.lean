import Mathlib.Tactic
import Mathlib.Data.Rat.BigOperators

/-! Exact scalar and small-component tables of the general FKS manuscript,
ported independently from the arithmetic definitions. This is not a proof of
the reductions from optimal matching swaps to these scalar comparisons. -/
namespace LeanSuite.FKSScalar
set_option maxHeartbeats 0

def a : ℚ := 1/3
def K : ℚ := 25/126
def L : ℚ := 49/78
def A (i : Nat) : ℚ := ((i:ℚ)-1)/((i:ℚ)^2-i+1)
def b (i : Nat) : ℚ := a - A i

def coeff (f : ℚ → ℚ) : ℚ × ℚ × ℚ :=
  let q := (f 2+f 0)/2-f 1
  (q, f 1-f 0-q, f 0)

def qmax (f : ℚ → ℚ) (lo hi : ℚ) : ℚ :=
  let (q,p,_) := coeff f
  let x := -p/(2*q)
  let ends := max (f lo) (f hi)
  if q<0 ∧ lo≤x ∧ x≤hi then max ends (f x) else ends

def peak (f : ℚ → ℚ) : ℚ :=
  let (q,p,c) := coeff f
  c-p*p/(4*q)

def U (u : ℚ) : ℚ := (9/14)*(2/3-u)
def oneLeaf (u x y h : ℚ) : ℚ :=
  2*u/3+(13/21-K*u)*(x+y+h)-a-(u+h)^2-2*x*y

def smallStarVal (u w theta : ℚ) (useCap strong : Bool) : ℚ :=
  let v := if useCap then U u else 0
  let base := 2*u/3+(13/21-K*u)*(v+w)-a+w^2-2*theta*(u+v)*w
  base-(1-theta^2)*(if strong then 2*w^2 else u^2/3)

def smallRegion (lo hi theta : ℚ) (strong : Bool) : ℚ :=
  let f := fun w cap => qmax (fun u => smallStarVal u w theta cap strong) 0 (2/3)
  max (max (f lo false) (f lo true)) (max (f hi false) (f hi true))

def B0 (u w : ℚ) : ℚ :=
  2*u/3+U u*(13/21-K*u)+(a+A 4-L*u)*w-a-3*w^2

def bracket (u : ℚ) (t s : Nat) : ℚ :=
  -2*a+(u+2*a)/t+9/14*(13/21-K*u)+(2*a-u)/s

theorem stars_arithmetic :
    qmax (fun u => oneLeaf u (U u) 0 0) 0 (2/3) < 0 ∧
    qmax (fun u => peak (fun h => oneLeaf u (U u-h) (U u-h) h)) 0 (2/3) < 0 ∧
    smallRegion 0 (3/25) (12/25) false = -8093709/5806622500 ∧
    smallRegion (3/25) (6/25) (7/10) false = -143/39375 ∧
    smallRegion (6/25) (3/7) (19/25) true = -155629/24609375 ∧
    (2:ℚ)*(19/25)^2 ≥ 1 ∧
    qmax (fun u => peak (fun w => B0 u w-u^2/4)) 0 a < 0 ∧
    qmax (fun u => peak (fun w => B0 u w-u*(a-w)+3/4*(a-w)^2)) a (2/3) < 0 ∧
    qmax (fun u => peak (fun w => B0 u w-u^2/4-(a-w)/160)) 0 (2/3) = -712391/4205260800 ∧
    qmax (fun u => B0 u 0-u^2/4) 0 (2/3) = 0 ∧
    (a+A 4)/(a-1/160) ≤ 2 ∧ L*(1/96) ≥ 1/160 ∧
    max (bracket 0 4 11) (bracket (2*a) 4 11) < 0 ∧
    max (bracket 0 5 16) (bracket (2*a) 5 16) = -64/735 ∧ K < 64/245 := by
  native_decide

def chargeR (t q : Nat) : ℚ :=
  max 0 (((t:ℚ)-4)/(3*t)-2*K*((t:ℚ)-q)/(3*t)+K^2*q*((t:ℚ)-q)/(12*t))

def sideCost (isShort : Bool) (side : List Nat) : ℚ :=
  let budget := ((side.filter (fun i => i≤4)).sum)
  let p := side.count 2
  let raw := budget-(p-1)
  let cap := if isShort then min raw 5 else raw
  let weight := fun t : Nat =>
    if t=4 then if side=[2,2,2] ∨ side.length=1 then 0 else 1/160
    else if 5 ∈ side then ((t:ℚ)-4)/(3*t)
    else min (((t:ℚ)-4)/(3*t)) (chargeR t (min (2*p) (min (p+1) t)))
  let dp : Array ℚ := (List.range (budget+1)).foldl (fun prev x =>
    let values := (List.range' 4 (min (x+1) cap+1-4)).map
      (fun t => weight t + prev[x+1-t]?.getD 0)
    prev.push (values.foldl max 0)) #[]
  dp[budget]?.getD 0

def sides (n : Nat) : List (List Nat) :=
  let rec all : Nat → List (List Nat)
    | 0 => [[]]
    | n+1 => ([2,3,4,5] : List Nat).flatMap (fun i => (all n).map (fun xs => i::xs))
  (all n).filter (fun l => decide (l.Pairwise (·≤·)))

def sideCheck : Bool :=
  ([1,2,3] : List Nat).all (fun n =>
    (sides n).all (fun side =>
      let total := sideCost false side
      let limit : ℚ := if n=1 then 0 else if n=2 then 1/24 else 1/5
      let deficit := (side.map b).sum-total
      let target : ℚ := if side=[2,2,2] then 0 else if side=[2,2,3] then -1/400 else 1/400
      decide (total ≤ limit ∧ (n=3 → deficit ≥ target))))

theorem component_arithmetic :
    ((List.range' 2 7).map (fun i => ((a+A i)*i/(i+1)))).foldl max 0 = 13/28 ∧
    a+A 8 < 13/28 ∧ 0 < 2*K/3-12*K^2/12 ∧
    chargeR 5 3 = 2809/158760 ∧ chargeR 6 3 = 6337/127008 ∧
    (List.range' 5 8).all (fun t =>
      ([(0,100),(2,90),(3,80)] : List (Nat × Nat)).all (fun (q,m) =>
        decide (q≠3 ∨ t≤7) == false || decide (chargeR t q ≤ ((t:ℚ)-1)/m))) = true ∧
    sideCheck = true ∧ b 3 - sideCost true [2,2,3] ≥ 1/100 ∧
    2*((13:ℚ)/14+1/24) < 2 ∧ (13:ℚ)/14+2+1/24+1/400 < 3 := by
  native_decide

#print axioms stars_arithmetic
#print axioms component_arithmetic
end LeanSuite.FKSScalar
