import Suite.FKSSamplingGroundOpening

namespace FKS

private theorem two_set_other {V : Type*} [DecidableEq V] (X : Finset V) (hX : X.card=2)
    {u : V} (_hu : u∈X) : ∃ v∈X,v≠u := by
  obtain ⟨a,b,hne,rfl⟩ := Finset.card_eq_two.mp hX
  by_cases H : a=u
  · exact ⟨b,by simp,fun H' => hne (H.trans H'.symm)⟩
  · exact ⟨a,by simp,H⟩

private theorem two_set_exact_pair {V : Type*} [DecidableEq V]
    (X : Finset V) (hX : X.card=2) {u v : V} (hu : u∈X) (hv : v∈X) (hne : u≠v) :
    X={u,v} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hu
    · simpa using (Finset.mem_singleton.mp hw).symm ▸ hv
  · simpa [hne] using hX.le

/-- Its rank-two labels really form a simple ground path on seven
different vertices, rather than just a six-node path in the link graph. -/
theorem six_link_edges_are_ground_path {V : Type*} [DecidableEq V] (ed : Fin 6→Finset V)
    (hRank : ∀ i,(ed i).card=2)
    (hNear : ∀ i : Fin 5, ¬Disjoint (ed i.castSucc) (ed i.succ))
    (hFar : ∀ i j : Fin 6, i.val+1 < j.val → Disjoint (ed i) (ed j)) :
    ∃ v : Fin 7→V, Function.Injective v ∧ ∀ i : Fin 6, ed i={v i.castSucc,v i.succ} := by
  classical
  have hBoth (i : Fin 5) : ∃ u, u∈ed i.castSucc ∧ u∈ed i.succ := by
    obtain ⟨u,hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (hNear i)
    exact ⟨u,Finset.mem_inter.mp hu⟩
  choose mid hm using hBoth
  have hd {i j : Fin 5} (hij : i.val < j.val) : mid i≠mid j := by
    intro H
    have hSep := Finset.disjoint_left.mp (hFar i.castSucc j.succ (by
      change i.val+1 < j.val+1; omega))
    exact hSep (hm i).1 (H.symm ▸ (hm j).2)
  have hInj : Function.Injective mid := by
    intro i j H
    by_contra h
    rcases lt_or_gt_of_ne h with L|L
    · exact hd L H
    · exact hd L H.symm
  obtain ⟨s,hs,hs0⟩ := two_set_other (ed 0) (hRank 0) (hm 0).1
  obtain ⟨t,ht,ht4⟩ := two_set_other (ed 5) (hRank 5) (hm 4).2
  have hsM (i : Fin 5) : s≠mid i := by
    intro H
    by_cases h0 : i=0
    · subst i; exact hs0 H
    have hij : (0:Fin 6).val+1 < i.succ.val := by
      have H' : i.val≠0 := fun h => h0 (Fin.ext h)
      change 0+1 < i.val+1
      omega
    exact (Finset.disjoint_left.mp (hFar 0 i.succ hij)) hs (H.symm ▸ (hm i).2)
  have htM (i : Fin 5) : t≠mid i := by
    intro H
    by_cases h4 : i=4
    · subst i; exact ht4 H
    have hij : i.castSucc.val+1 < (5:Fin 6).val := by
      have H' : i.val≠4 := fun h => h4 (Fin.ext h)
      have hI := i.isLt
      change i.val+1 < 5
      omega
    exact (Finset.disjoint_left.mp (hFar i.castSucc 5 hij)) (H ▸ (hm i).1) ht
  have hst : s≠t := fun H =>
    (Finset.disjoint_left.mp (hFar 0 5 (by decide))) hs (H.symm ▸ ht)
  let f (i : Fin 7) : V :=
    if h0 : i.val=0 then s else if h6 : i.val=6 then t else mid ⟨i.val-1,by omega⟩
  refine ⟨f,?_,?_⟩
  · intro i j H
    by_cases hi0 : i.val=0 <;> by_cases hj0 : j.val=0
    · exact Fin.ext (hi0.trans hj0.symm)
    · by_cases hj6 : j.val=6
      · have HH : s=t := by simpa only [f,dif_pos hi0,dif_neg hj0,dif_pos hj6] using H
        exact (hst HH).elim
      · simp only [f,dif_pos hi0,dif_neg hj0,dif_neg hj6] at H
        exact (hsM _ H).elim
    · by_cases hi6 : i.val=6
      · have HH : t=s := by simpa only [f,dif_pos hj0,dif_neg hi0,dif_pos hi6] using H
        exact (hst HH.symm).elim
      · simp only [f,dif_pos hj0,dif_neg hi0,dif_neg hi6] at H
        exact (hsM _ H.symm).elim
    · by_cases hi6 : i.val=6 <;> by_cases hj6 : j.val=6
      · exact Fin.ext (hi6.trans hj6.symm)
      · simp only [f,dif_neg hi0,dif_neg hj0,dif_pos hi6,dif_neg hj6] at H
        exact (htM _ H).elim
      · simp only [f,dif_neg hi0,dif_neg hj0,dif_neg hi6,dif_pos hj6] at H
        exact (htM _ H.symm).elim
      · simp only [f,dif_neg hi0,dif_neg hj0,dif_neg hi6,dif_neg hj6] at H
        have Eq : i.val-1=j.val-1 := congrArg Fin.val (hInj H)
        exact Fin.ext (by omega)
  · intro i
    fin_cases i
    · change ed 0={s,mid 0}
      exact two_set_exact_pair _ (hRank 0) hs (hm 0).1 hs0
    · change ed 1={mid 0,mid 1}
      exact two_set_exact_pair _ (hRank 1) (hm 0).2 (hm 1).1 (hd (by decide))
    · change ed 2={mid 1,mid 2}
      exact two_set_exact_pair _ (hRank 2) (hm 1).2 (hm 2).1 (hd (by decide))
    · change ed 3={mid 2,mid 3}
      exact two_set_exact_pair _ (hRank 3) (hm 2).2 (hm 3).1 (hd (by decide))
    · change ed 4={mid 3,mid 4}
      exact two_set_exact_pair _ (hRank 4) (hm 3).2 (hm 4).1 (hd (by decide))
    · change ed 5={mid 4,t}
      exact two_set_exact_pair _ (hRank 5) (hm 4).2 ht ht4.symm

#print axioms six_link_edges_are_ground_path
end FKS
