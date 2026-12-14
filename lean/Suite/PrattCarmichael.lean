import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Exact finite audits of the Carmichael-iteration data in supplements/pratt.
The usual prime-power formula is explicitly defined below. Unit-group minimality
is proved here for the audited finite range, not asserted as an all-n result.
None of these finite claims establish the asymptotic stopping-time bound.
-/
namespace Pratt

def carBlock (p k : ℕ) : ℕ :=
  if p = 2 ∧ 3 ≤ k then 2 ^ (k - 2) else p ^ (k - 1) * (p - 1)

def carFormula (n : ℕ) : ℕ :=
  let fs := n.primeFactorsList
  fs.eraseDups.foldl (fun a p => Nat.lcm a (carBlock p (fs.count p))) 1

def carDepthFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n ≤ 1 then 0 else 1 + carDepthFuel k (carFormula n)

def carDepth (n : ℕ) : ℕ := carDepthFuel n n

def carUnitTest (n k : ℕ) : Bool :=
  (List.range n).all (fun a => if Nat.Coprime a n then decide (a^k % n = 1) else true)

def carUnitRange : Bool :=
  (List.range 161).all fun n =>
    if n < 2 then true else
      let k := carFormula n
      carUnitTest n k &&
      (List.range k).all (fun j => if j = 0 then true else !(carUnitTest n j))

theorem car_unit_range_check : carUnitRange = true := by
  native_decide

theorem car_unit_minimal_finite (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 160) :
    carUnitTest n (carFormula n) = true ∧
      ∀ j, 0 < j → j < carFormula n → carUnitTest n j = false := by
  have hh := List.all_eq_true.mp car_unit_range_check n (List.mem_range.mpr (by omega))
  simp only [if_neg (not_lt.mpr hn), Bool.and_eq_true] at hh
  exact ⟨hh.1, fun j hj hlt => by
    have := List.all_eq_true.mp hh.2 j (List.mem_range.mpr hlt)
    simpa [show j ≠ 0 by omega] using this⟩

theorem carUnitTest_iff (n k : ℕ) :
    carUnitTest n k = true ↔ ∀ a < n, Nat.Coprime a n → a^k % n = 1 := by
  rw [carUnitTest, List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h a ha hc
    simpa [hc] using h a ha
  · intro h a ha
    by_cases hc : Nat.Coprime a n
    · simp [hc,h a ha hc]
    · simp [hc]

/-- Forward recurrence with a cached array of earlier stopping times.
Each prime-power component divides n and is either strictly earlier or n itself. -/
def carSummary (bound : ℕ) : Bool × ℕ :=
  let (ok,m,_) := (List.range (bound + 1)).foldl (fun (ok,m,depth) n =>
    if n < 2 then (ok,m,depth.push 0) else
      let fs := n.primeFactorsList
      let groups := fs.eraseDups.map (fun p => (p,fs.count p))
      let next := groups.foldl (fun a (p,k) => Nat.lcm a (carBlock p k)) 1
      let d := 1 + depth[next]!
      let split := groups.foldl (fun a (p,k) =>
        let power := p^k
        max a (if power = n then d else depth[power]!)) 0
      (ok && decide (0 < next ∧ next < n ∧ d = split),max m d,depth.push d)) (true,0,#[])
  (ok,m)

theorem car_stopping_stats_100000 : carSummary 100000 = (true,11) := by
  native_decide

#print axioms car_unit_minimal_finite
#print axioms car_stopping_stats_100000
end Pratt
