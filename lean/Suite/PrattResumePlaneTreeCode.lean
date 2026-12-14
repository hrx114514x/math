import Suite.PrattResumeManuscriptForms

namespace Pratt
open scoped BigOperators
set_option maxHeartbeats 900000

/-- A plane forest of children of the implicit root. Each constructor
    represents one vertex, its child forest, and its following siblings. -/
inductive PlaneForest where
  | empty
  | branch (children siblings : PlaneForest)

def PlaneForest.nodes : PlaneForest→ℕ
  | .empty => 0
  | .branch a b => 1+a.nodes+b.nodes

def PlaneForest.contour : PlaneForest→List Bool
  | .empty => []
  | .branch a b => true::(a.contour ++ false::b.contour)

theorem PlaneForest.contour_length (f : PlaneForest) :
    f.contour.length=2*f.nodes := by
  induction f with
  | empty => rfl
  | branch a b ha hb => simp only [PlaneForest.contour,PlaneForest.nodes,
      List.length_cons,List.length_append,ha,hb]; omega

/-- The decoder stops at the next closing edge and consumes a complete
    primitive bracketed child before reading the sibling forest. -/
def readPlaneForest : ℕ → List Bool → Option (PlaneForest × List Bool)
  | 0,_ => none
  | _+1, [] => some (.empty,[])
  | _+1, false::xs => some (.empty,false::xs)
  | n+1, true::xs => do
    let (a, rem) ← readPlaneForest n xs
    match rem with
    | false::tail =>
        let (b, suffix) ← readPlaneForest n tail
        some (.branch a b,suffix)
    | _ => none

theorem PlaneForest.read_contour (f : PlaneForest) (n : ℕ) (hn : f.nodes < n)
    (suffix : List Bool) :
    readPlaneForest n (f.contour ++ false::suffix)=some (f,false::suffix) := by
  induction f generalizing n suffix with
  | empty =>
      cases n with
      | zero => simp [PlaneForest.nodes] at hn
      | succ n => rfl
  | branch a b ha hb =>
      cases n with
      | zero => simp [PlaneForest.nodes] at hn
      | succ n =>
          have h1 : a.nodes < n := by simp only [PlaneForest.nodes] at hn; omega
          have h2 : b.nodes < n := by simp only [PlaneForest.nodes] at hn; omega
          simp only [PlaneForest.contour,List.cons_append,List.append_assoc,readPlaneForest]
          rw [ha n h1 (b.contour ++ false::suffix)]
          change (do let p ← readPlaneForest n (b.contour ++ false::suffix); some (PlaneForest.branch a p.1,p.2)) = _
          rw [hb n h2 suffix]
          rfl

theorem PlaneForest.contour_injective : Function.Injective PlaneForest.contour := by
  intro x y h
  have H := congrArg List.length h
  rw [PlaneForest.contour_length,PlaneForest.contour_length] at H
  have hN : x.nodes=y.nodes := by omega
  let k := x.nodes+1
  have hx := x.read_contour k (by unfold k; omega) []
  have hy := y.read_contour k (by unfold k; omega) []
  rw [h] at hx
  have E := hx.symm.trans hy
  injection E with E
  exact (Prod.mk.inj E).1

/-- Every actual j-edge plane shape has a unique binary contour of
    length 2j, hence the source's exact upper bound 4^j. -/
theorem pratt_plane_shape_count (j : ℕ) :
    Nat.card {f : PlaneForest // f.nodes=j}≤4^j := by
  classical
  let F (f : {f : PlaneForest // f.nodes=j}) (i : Fin (2*j)) : Bool :=
    f.val.contour[i.val]'(by rw [PlaneForest.contour_length,f.prop]; exact i.isLt)
  have hInj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    apply PlaneForest.contour_injective
    have ha : a.val.contour.length=2*j := by rw [PlaneForest.contour_length,a.prop]
    have hb : b.val.contour.length=2*j := by rw [PlaneForest.contour_length,b.prop]
    apply List.ext_getElem (ha.trans hb.symm)
    intro i hia hib
    exact congrFun h ⟨i,ha ▸ hia⟩
  have H := Nat.card_le_card_of_injective F hInj
  have hCard : Nat.card (Fin (2*j) → Bool) = 2^(2*j) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [hCard] at H
  simpa only [pow_mul,show (2:ℕ)^2=4 by norm_num] using H

#print axioms pratt_plane_shape_count
end Pratt
