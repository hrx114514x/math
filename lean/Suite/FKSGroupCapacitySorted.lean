import Suite.FKSGroupCapacityPacking

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

/-- The manuscript's ordered-pair estimate a₁+2∑aⱼ≤L rebuilt on actual
consecutive positions. Each selected job except the first is paired with
an unused job of at least its size in the preceding pair of positions. -/
theorem sorted_pair_selection_load (n : ℕ) (w : Fin n → ℝ) (chosen : Finset (Fin n))
    (hn : chosen.Nonempty) (hw : ∀ i, 0 ≤ w i)
    (hdesc : Antitone w)
    (hinj : Set.InjOn (fun j : Fin n => j.1 / 2) (chosen : Set (Fin n))) :
    ∃ head ∈ chosen, (∀ j ∈ chosen, w j ≤ w head) ∧
      w head + 2*(∑ j ∈ chosen.erase head,w j) ≤ ∑ j,w j := by
  classical
  let head := chosen.min' hn
  have hh : head ∈ chosen := Finset.min'_mem chosen hn
  have hm (j : Fin n) (hj : j ∈ chosen) : head ≤ j := Finset.min'_le chosen j hj
  let tail := chosen.erase head
  have hpos (j : Fin n) (hj : j ∈ tail) : 2 ≤ j.1 := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
    have Hm : head.1 ≤ j.1 := hm j hmem
    by_contra! H
    have hEq : head.1/2=j.1/2 := by omega
    exact hne (hinj hh hmem hEq).symm
  have bounds (j : Fin n) (hj : 2 ≤ j.1) :
      2*(j.1/2-1)+1 < j.1 := by omega
  let first (j : Fin n) (hj : 2 ≤ j.1) : Fin n :=
    ⟨2*(j.1/2-1), (lt_of_le_of_lt (Nat.le_add_right _ 1) (bounds j hj)).trans j.2⟩
  let second (j : Fin n) (hj : 2 ≤ j.1) : Fin n :=
    ⟨2*(j.1/2-1)+1, (bounds j hj).trans j.2⟩
  let mate (j : Fin n) : Fin n :=
    if hj : 2 ≤ j.1 then
      if first j hj ∈ chosen then second j hj else first j hj
    else j
  have mate_data (j : Fin n) (hj : j ∈ tail) :
      mate j ∉ chosen ∧ (mate j).1/2=j.1/2-1 ∧ mate j ≤ j := by
    have hj2 := hpos j hj
    have Hfst : (first j hj2).1 / 2 = j.1/2-1 := by dsimp [first]; omega
    have Hsnd : (second j hj2).1 / 2 = j.1/2-1 := by dsimp [second]; omega
    have Hflt : first j hj2 ≤ j := by
      have H := bounds j hj2
      change 2*(j.1/2-1)≤j.1
      omega
    have Hslt : second j hj2 ≤ j := Nat.le_of_lt (bounds j hj2)
    have Hne : first j hj2 ≠ second j hj2 := by
      intro H
      have H' := congrArg Fin.val H
      dsimp [first,second] at H'
      omega
    by_cases H : first j hj2 ∈ chosen
    · simp only [mate,dif_pos hj2,if_pos H]
      exact ⟨fun H₂ => Hne (hinj H H₂ (Hfst.trans Hsnd.symm)),Hsnd,Hslt⟩
    · simp only [mate,dif_pos hj2,if_neg H]
      exact ⟨H,Hfst,Hflt⟩
  have Hi : Set.InjOn mate (tail : Set (Fin n)) := by
    intro j hj k hk H
    have HJ := (mate_data j hj).2.1
    have HK := (mate_data k hk).2.1
    have HE := congrArg (fun v : Fin n => v.1/2) H
    have hj2 := hpos j hj
    have hk2 := hpos k hk
    have hEq : j.1/2=k.1/2 := by omega
    exact hinj (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hk).2 hEq
  let unused := tail.image mate
  have Hd : Disjoint chosen unused := Finset.disjoint_left.mpr (fun z hz hu => by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    exact (mate_data j hj).1 hz)
  have Hmate : (∑ j ∈ tail,w j) ≤ ∑ j ∈ unused,w j := by
    unfold unused
    rw [Finset.sum_image (fun j hj k hk H => Hi hj hk H)]
    exact Finset.sum_le_sum (fun j hj => hdesc (mate_data j hj).2.2)
  have Hsum := Finset.sum_le_sum_of_subset_of_nonneg (s:=chosen∪unused)
    (t:=(Finset.univ : Finset (Fin n))) (f:=w) (Finset.subset_univ _) (fun j _ _ => hw j)
  rw [Finset.sum_union Hd] at Hsum
  have Hhead := Finset.sum_erase_add chosen w hh
  change (∑ j ∈ tail,w j)+w head=(∑ j ∈ chosen,w j) at Hhead
  exact ⟨head,hh,fun j hj => hdesc (hm j hj),by linarith only [Hmate,Hsum,Hhead]⟩

#print axioms sorted_pair_selection_load
end
end FKS
