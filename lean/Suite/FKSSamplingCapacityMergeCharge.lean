import Suite.FKSSamplingCapacityMerge

namespace FKS
set_option maxHeartbeats 2000000

def capGridFindCharged {α : Type} (test : α→Bool) : List α→Option α×ℕ
  | [] => (none,0)
  | a::l =>
    if test a then (some a,1)
    else let out := capGridFindCharged test l
         (out.1,out.2+1)

theorem cap_grid_find_charged_choice {α : Type} (test : α→Bool) (l : List α) :
    (capGridFindCharged test l).1=l.find? test := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : test a <;> simp [capGridFindCharged,List.find?_cons,h,ih]

theorem cap_grid_find_charged_visits {α : Type} (test : α→Bool) (l : List α) :
    (capGridFindCharged test l).2≤l.length := by
  induction l with
  | nil => simp [capGridFindCharged]
  | cons a l ih =>
    simp only [capGridFindCharged,List.length_cons]
    split
    · omega
    · exact Nat.succ_le_succ ih

/-- Same algorithm as the literal first-compatible-pair packer, returning
the number of pair predicates that were actually evaluated. -/
def capGridMergeRunCharged {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ) :
    ℕ→(Fin m→Fin m)→(Fin m→Fin m)×ℕ
  | 0,l => (l,0)
  | fuel+1,l =>
    let scan := capGridFindCharged (fun p=>decide (capGridMergeTest jobs x D l p)) (capGridMergePairs m)
    match scan.1 with
    | none => (l,scan.2)
    | some (a,b) =>
      let out := capGridMergeRunCharged jobs x D fuel (capGridMergeLabel l a b)
      (out.1,scan.2+out.2)

theorem cap_grid_merge_run_charged_eq {m : ℕ} (jobs : Finset (Fin m))
    (x : Fin m→ℕ) (D k : ℕ) (l : Fin m→Fin m) :
    (capGridMergeRunCharged jobs x D k l).1=(capGridMergeRun jobs x D k l).1 := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    simp only [capGridMergeRunCharged,capGridMergeRun,cap_grid_find_charged_choice,capGridPickMerge]
    generalize H : (capGridMergePairs m).find? (fun p => decide (capGridMergeTest jobs x D l p)) = F
    cases F with
    | none => rfl
    | some p =>
      rcases p with ⟨a,b⟩
      exact ih _

theorem cap_grid_merge_run_charged_bound {m : ℕ} (jobs : Finset (Fin m))
    (x : Fin m→ℕ) (D k : ℕ) (l : Fin m→Fin m) :
    (capGridMergeRunCharged jobs x D k l).2≤k*(m*m) := by
  induction k generalizing l with
  | zero => simp [capGridMergeRunCharged]
  | succ k ih =>
    let S := capGridFindCharged (fun p=>decide (capGridMergeTest jobs x D l p)) (capGridMergePairs m)
    have hS : S.2≤m*m := (cap_grid_find_charged_visits _ _).trans_eq (cap_grid_merge_pairs_length m)
    change (match S.1 with
      | none => (l,S.2)
      | some (a,b) =>
        let out := capGridMergeRunCharged jobs x D k (capGridMergeLabel l a b)
        (out.1,S.2+out.2)).2≤(k+1)*(m*m)
    rw [Nat.add_mul,one_mul]
    split
    · exact hS.trans (Nat.le_add_left _ _)
    · exact (Nat.add_le_add hS (ih _)).trans_eq (Nat.add_comm _ _)

/-- Exact number of predicates of the executable merge pass is at most
m cubed (even if it never finds a merge in the last scan). -/
theorem cap_grid_pack_pair_budget {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ) :
    let p := capGridMergeRunCharged jobs x D jobs.card id
    p.1=(capGridPack jobs x D).1 ∧ p.2≤m^3 := by
  refine ⟨cap_grid_merge_run_charged_eq jobs x D jobs.card id,?_⟩
  refine (cap_grid_merge_run_charged_bound jobs x D jobs.card id).trans ?_
  have h : jobs.card≤m := (Finset.card_le_univ jobs).trans_eq (Fintype.card_fin m)
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

#print axioms cap_grid_pack_pair_budget
end FKS
