import Suite.MatroidPressureData
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MatroidPressure

abbrev Elem := Fin 769
abbrev Color := Fin 6
abbrev Block := Fin 129
abbrev F := ZMod 1009
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def demand (e : Nat) : Nat :=
  if e < 72 then 28 else if e < 198 then 20 else if e < 303 then 22 else 21

def group (e : Nat) : Nat :=
  if e < 72 then 0 else if e < 198 then 1 else if e < 303 then 2 else 3

def row (i : Color) (j : Block) : List Nat := rows[129 * i.val + j.val]?.getD []

def profile (r : List Nat) : List Nat :=
  (List.range 4).map (fun t => (r.filter fun e => group e == t).length)

def expectedProfile (j : Block) : List Nat :=
  if j.val < 3 then [4,7,0,0] else if j.val < 23 then [3,0,0,2]
  else if j.val < 128 then [0,1,1,4] else [0,0,0,6]

def intendedRank (j : Block) : Nat := if j.val < 3 then 2 else 1

def rankTwo (j : Block) : Bool := j.val < 3

def rowMass (r : List Nat) : Nat := (r.map demand).sum

def localPressure (j : Block) (e : Nat) : Nat :=
  if rankTwo j then if e < 72 then 23 else 17 else 20

def pressure (e : Elem) : Nat :=
  (((List.finRange 6).flatMap fun i =>
    ((List.finRange 129).filter fun j => (row i j).contains e.val).map
      fun j => localPressure j e.val)).sum

theorem size_data : rows.size = 774 ∧ rowsMinor.size = 769 := by native_decide

theorem color_partitions (i : Color) :
    (((List.finRange 129).flatMap (row i)).mergeSort (· ≤ ·)) = List.range 769 := by
  revert i
  native_decide

theorem row_facts (i : Color) (j : Block) :
    (row i j).Nodup ∧ (∀ b ∈ row i j, b < 769) ∧
    profile (row i j) = expectedProfile j ∧
    rowMass (row i j) = 126 * intendedRank j ∧
    (j.val < 3 → rowMass ((row i j).filter fun e => e < 72) < 126) := by
  -- The bound on arbitrary naturals is encoded as a decidable list fold.
  have h : ∀ i : Color, ∀ j : Block,
      (row i j).Nodup ∧ ((row i j).all fun b => b < 769) = true ∧
      profile (row i j) = expectedProfile j ∧
      rowMass (row i j) = 126 * intendedRank j ∧
      (j.val < 3 → rowMass ((row i j).filter fun e => e < 72) < 126) := by
    native_decide
  obtain ⟨hn,hb,hp,hm,hq⟩ := h i j
  exact ⟨hn,fun b hb' => of_decide_eq_true (List.all_eq_true.mp hb b hb'),hp,hm,hq⟩

theorem pressure_values (e : Elem) :
    pressure e = (if e.val < 72 then 123 else if e.val < 198 then 117 else 120) := by
  revert e
  native_decide

theorem total_weight : ((List.range 769).map demand).sum = 126 * 132 := by
  native_decide

/-- Exact integer encoding of p(e) − 5 x(e) − τ ≥ 13/450.
    The common denominator is 6300. -/
theorem pressure_margin (e : Elem) :
    pressure e * 315 ≥ demand e.val * 250 + 501 * 63 + 182 := by
  revert e
  native_decide

theorem pressure_margin_attained :
    pressure 0 * 315 = demand 0 * 250 + 501 * 63 + 182 := by
  native_decide

def x (e : Elem) : ℚ := (demand e.val : ℚ) / 126
def p (e : Elem) : ℚ := (pressure e : ℚ) / 20

theorem surplus (e : Elem) : 13/450 ≤ p e - 5*x e - 501/100 := by
  have hn := pressure_margin e
  have hn' : (demand e.val : ℚ) * 250 + 501 * 63 + 182 ≤ (pressure e : ℚ) * 315 := by
    exact_mod_cast hn
  unfold x p
  linarith

theorem surplus_exact : p 0 - 5*x 0 - 501/100 = 13/450 := by
  native_decide

/-- Exact local mixture from the paper, before division by τ. -/
theorem rank_two_mixture :
    let h : ℚ := 3/10
    let hu : ℚ := 53/90
    let uu : ℚ := 47/180
    0 ≤ h ∧ 0 ≤ hu ∧ 0 ≤ uu ∧ h+hu+uu ≤ 501/100 ∧
    (h+hu)/4 = 2/9 ∧ (hu+2*uu)/7 = 10/63 ∧
    h+hu+uu = 23/20 ∧ hu+uu = 17/20 := by norm_num

def digit (b : UInt8) : Nat :=
  if b.toNat < 58 then b.toNat - 48 else b.toNat - 87

def decode (b : ByteArray) (i : Nat) : Nat :=
  digit (b.get! (2*i))*32 + digit (b.get! (2*i+1))

def colors (e : Nat) : List Nat :=
  (List.range (demand e)).map fun i => decode (colorTable[e]?.getD ByteArray.empty) i

theorem element_colors (e : Elem) :
    (colors e.val).length = demand e.val ∧ (colors e.val).Nodup ∧
    ((colors e.val).all fun c => c < 293) = true := by
  revert e
  native_decide

theorem block_colors_disjoint (i : Color) (j : Block) :
    ((row i j).flatMap colors).Nodup := by
  revert i j
  native_decide

theorem uses_color_292 : ∃ e : Elem, 292 ∈ colors e.val := by native_decide

theorem dilation_below_five : (293/126 : ℚ) < 5 := by norm_num


#print axioms surplus
#print axioms block_colors_disjoint
end MatroidPressure
