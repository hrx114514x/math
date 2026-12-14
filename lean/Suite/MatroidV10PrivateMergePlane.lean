import Suite.MatroidV10RigidityFullGroup

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Saturation and full plane geometry survive arbitrary parallel-line
    duplication, by exact weighted merging of identical projected edges. -/
theorem private_near_plane_slots_after_merging
    (ed : E → Finset V) (col : V → C) (d : ℕ) (hd : 2≤d)
    (hC : Fintype.card C=d+1)
    (hSize : ∀ e,(ed e).card=d+1)
    (hColor : ∀ e c,∃! v,v∈ed e ∧ col v=c)
    (hInt : ∀ e f, ∃ v,v∈ed e ∧ v∈ed f)
    (x : E → ℝ) (hx : x∈FKS.fracSet ed)
    (hNear : (d:ℝ)-(∑ e : E,x e)<1/(2*((d:ℝ)+1))) :
    (∀ e v, v∈ed e → 1-((d:ℝ)-(∑ f : E,x f))≤rankLoad x (FKS.vertexRow ed v)) ∧
    (∀ c,(usedColorPoints ed col c).card=d) := by
  classical
  let F := {A : Finset V // ∃ e,ed e=A}
  let edge (A : F) := A.val
  let project (e : E) : F := ⟨ed e,⟨e,rfl⟩⟩
  let w (A : F) := ∑ e ∈ (Finset.univ : Finset E).filter (fun e => project e=A),x e
  have hW : (∑ A : F,w A)=∑ e : E,x e := Finset.sum_fiberwise Finset.univ project x
  have hRow (v : V) : rankLoad w (FKS.vertexRow edge v)=rankLoad x (FKS.vertexRow ed v) := by
    unfold rankLoad FKS.vertexRow
    have hFiltered (A : F) : (if v∈edge A then w A else 0) =
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e => project e=A),if v∈ed e then x e else 0 := by
      by_cases hv : v∈edge A
      · rw [if_pos hv]
        apply Finset.sum_congr rfl
        intro e he
        have heq : ed e=edge A := congrArg Subtype.val (Finset.mem_filter.mp he).2
        simp [heq,hv]
      · rw [if_neg hv]
        symm
        apply Finset.sum_eq_zero
        intro e he
        have heq : ed e=edge A := congrArg Subtype.val (Finset.mem_filter.mp he).2
        simp [heq,hv]
    simp_rw [Finset.sum_filter,hFiltered]
    exact Finset.sum_fiberwise Finset.univ project _
  have hW0 : w∈FKS.fracSet edge := by
    refine ⟨fun A => Finset.sum_nonneg (fun e _ => hx.1 e),?_⟩
    intro v
    change rankLoad w (FKS.vertexRow edge v)≤1
    rw [hRow]
    exact hx.2 v
  have hSize' (A : F) : (edge A).card=d+1 := by
    obtain ⟨e,he⟩ := A.property
    change ed e=edge A at he
    rw [← he]
    exact hSize e
  have hColor' (A : F) (c : C) : ∃! v,v∈edge A ∧ col v=c := by
    obtain ⟨e,he⟩ := A.property
    change ed e=edge A at he
    rw [← he]
    exact hColor e c
  have hInt' (A B : F) : ∃ v,v∈edge A ∧ v∈edge B := by
    obtain ⟨e,he⟩ := A.property
    obtain ⟨f,hf⟩ := B.property
    change ed e=edge A at he
    change ed f=edge B at hf
    rw [← he,← hf]
    exact hInt e f
  have hh := rigidity_full_good_group edge col d hd hC hSize' hColor' hInt'
    (fun _ _ h => Subtype.ext h) w hW0 (by rwa [hW])
  refine ⟨?_,?_⟩
  · intro e v he
    have hs := hh.2 (project e) v he
    rwa [hW,hRow] at hs
  · have hn : (d:ℝ)-1/(2*(d:ℝ)-1)<∑ A : F,w A := by
      rw [hW]
      have hdR : (2:ℝ)≤d := by exact_mod_cast hd
      have h := one_div_lt_one_div_of_lt (by linarith : 0<2*(d:ℝ)-1)
        (show 2*(d:ℝ)-1<2*((d:ℝ)+1) by linarith)
      linarith only [hNear,h]
    obtain ⟨z,hz,_,_,_,_,hCover,hCount,_⟩ :=
      near_extremal_partite_family_is_exact_plane edge col d hd hC hSize' hColor' hInt' w hW0 hn
    intro c
    have hEq : usedColorPoints ed col c=usedColorPoints (fun e : {A : F // 0<z A} => edge e.val) col c := by
      ext v
      simp only [usedColorPoints,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨e,he⟩,hc⟩
        obtain ⟨A,hA,hEq⟩ := hCover (project e)
        exact ⟨⟨⟨A,hA⟩,by rw [hEq]; exact he⟩,hc⟩
      · rintro ⟨⟨A,hA⟩,hc⟩
        obtain ⟨e,he⟩ := A.val.property
        exact ⟨⟨e,by rw [he]; exact hA⟩,hc⟩
    rw [hEq]
    exact hCount c

#print axioms private_near_plane_slots_after_merging
end
end MatroidBounds
