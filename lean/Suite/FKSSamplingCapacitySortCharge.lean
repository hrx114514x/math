import Mathlib.Data.List.Sort
import Suite.FKSSamplingCapacityCircleSort

namespace FKS
set_option maxHeartbeats 3600000

def capGridMergeCharged {α : Type} (le : α→α→Bool) : List α→List α→List α×ℕ
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs,y::ys =>
    if le x y then
      let r := capGridMergeCharged le xs (y::ys)
      (x::r.1,r.2+1)
    else
      let r := capGridMergeCharged le (x::xs) ys
      (y::r.1,r.2+1)

theorem cap_grid_merge_charged {α : Type} (le : α→α→Bool) (xs ys : List α) :
    (capGridMergeCharged le xs ys).1=List.merge xs ys le ∧
    (capGridMergeCharged le xs ys).2≤xs.length+ys.length := by
  match xs,ys with
  | [],ys => simp [capGridMergeCharged]
  | x::xs,[] => simp [capGridMergeCharged]
  | x::xs,y::ys =>
    by_cases h : le x y=true
    · have H := cap_grid_merge_charged le xs (y::ys)
      simp only [capGridMergeCharged,List.merge,h,if_true,List.length_cons]
      exact ⟨congrArg (x::·) H.1,by have := H.2; simp only [List.length_cons] at this; omega⟩
    · have H := cap_grid_merge_charged le (x::xs) ys
      simp only [capGridMergeCharged,List.merge,h,Bool.false_eq_true,if_false,List.length_cons]
      exact ⟨congrArg (y::·) H.1,by have := H.2; simp only [List.length_cons] at this; omega⟩
termination_by xs.length+ys.length

open List.MergeSort.Internal in
def capGridSortCharged {α : Type} (le : α→α→Bool) : (T : List α)→List α×ℕ
  | [] => ([],0)
  | [x] => ([x],0)
  | x::y::T =>
    let lr := splitInTwo ⟨x::y::T,rfl⟩
    let a := capGridSortCharged le lr.1
    let b := capGridSortCharged le lr.2
    let c := capGridMergeCharged le a.1 b.1
    (c.1,a.2+b.2+c.2)
termination_by T => T.length
decreasing_by
  all_goals simp_wf
  all_goals omega

open List.MergeSort.Internal in
theorem cap_grid_sort_charged {α : Type} (le : α→α→Bool) (T : List α) :
    (capGridSortCharged le T).1=T.mergeSort le ∧
    (capGridSortCharged le T).2≤T.length^2 := by
  match T with
  | [] => simp [capGridSortCharged.eq_1]
  | [a] => simp [capGridSortCharged.eq_2]
  | x::y::T =>
    let lr := splitInTwo ⟨x::y::T,rfl⟩
    have hL := lr.1.2
    have hR := lr.2.2
    have HA := cap_grid_sort_charged le lr.1
    have HB := cap_grid_sort_charged le lr.2
    let a := capGridSortCharged le lr.1
    let b := capGridSortCharged le lr.2
    have hAl : a.1.length=lr.1.val.length := by
      rw [show a.1=lr.1.val.mergeSort le from HA.1]
      exact (List.mergeSort_perm _ _).length_eq
    have hBl : b.1.length=lr.2.val.length := by
      rw [show b.1=lr.2.val.mergeSort le from HB.1]
      exact (List.mergeSort_perm _ _).length_eq
    have HM := cap_grid_merge_charged le a.1 b.1
    rw [hAl,hBl] at HM
    simp only [capGridSortCharged.eq_3,List.mergeSort.eq_3]
    refine ⟨?_,?_⟩
    · change (capGridMergeCharged le a.1 b.1).1=_
      rw [HM.1,show a.1=lr.1.val.mergeSort le from HA.1,
        show b.1=lr.2.val.mergeSort le from HB.1]
    · change a.2+b.2+(capGridMergeCharged le a.1 b.1).2≤_
      refine (Nat.add_le_add (Nat.add_le_add HA.2 HB.2) HM.2).trans ?_
      let p := lr.1.val.length
      let q := lr.2.val.length
      have hp : 0<p := by change 0<lr.1.val.length; rw [hL]; simp [List.length_cons] <;> omega
      have hq : 0<q := by change 0<lr.2.val.length; rw [hR]; simp [List.length_cons] <;> omega
      have hsum : (x::y::T).length=p+q := by
        change _=lr.1.val.length+lr.2.val.length
        rw [hL,hR]
        omega
      change p^2+q^2+(p+q)≤_
      rw [hsum]
      have hpq : p+q≤2*(p*q) := by
        have H1 : p≤p*q := Nat.le_mul_of_pos_right _ hq
        have H2 : q≤p*q := by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ hp
        omega
      nlinarith
termination_by T.length
decreasing_by
  all_goals simp_wf
  all_goals omega

#print axioms cap_grid_sort_charged
end FKS
