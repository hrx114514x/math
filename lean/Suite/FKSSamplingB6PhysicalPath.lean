import Suite.FKSSamplingB6TaggedPath
import Suite.FKSSamplingIndexedPath

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 2250000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Literal left/right path roles, seven distinct physical ground
points, and the actual simple ground path inside one component. -/
theorem actual_B6_has_ordered_physical_path (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (ha : Matching ed a) (hb : Matching ed b)
    (hA : (leftMatchingComponent ed a b C).card=3)
    (hB : (rightMatchingComponent ed a b C).card=3)
    (hCount : (actualComponentLinks ed a b C).card=5)
    (hr : ∀ j : ↥a ⊕ ↥b,linkComponentMk ed a b j=C  →  (ed (samplingTagLabel j)).card=2) :
    ∃ (l : Fin 3 ≃ ↥(leftMatchingComponent ed a b C))
      (r : Fin 3 ≃ ↥(rightMatchingComponent ed a b C)),
    let e : Fin 6 → E := ![(l 0).val,(r 0).val,(l 1).val,(r 1).val,(l 2).val,(r 2).val]
    Function.Injective e ∧
    (∀ i j : Fin 3,(ed (l i).val∩ed (r j).val).Nonempty↔i=j∨i.val=j.val+1) ∧
    ∃ (D : (groundTwoGraph ed).ConnectedComponent) (w : Fin 7 → D.supp)
      (p : (groundTwoComponent ed D).Walk (w 0) (w 6)),
      Function.Injective w ∧ p.IsPath ∧
      (∀ i : Fin 6,ed (e i)={(w i.castSucc).val,(w i.succ).val} ∧
        s(w i.castSucc,w i.succ)∈p.edges) := by
  classical
  obtain ⟨l,r,HR⟩ := actual_B6_has_ordered_tagged_path ed a b C ha hb hA hB hCount hr
  let e : Fin 6 → E := ![(l 0).val,(r 0).val,(l 1).val,(r 1).val,(l 2).val,(r 2).val]
  obtain ⟨hLA,hRB,_,_⟩ := matchingComponent_closures ed a b C
  have hRankL (i : Fin 3) : (ed (l i).val).card=2 := by
    obtain ⟨H,HC⟩ := (mem_leftMatchingComponent ed a b C (l i).val).mp (l i).property
    exact hr (Sum.inl ⟨_,H⟩) HC
  have hRankR (i : Fin 3) : (ed (r i).val).card=2 := by
    obtain ⟨H,HC⟩ := (mem_rightMatchingComponent ed a b C (r i).val).mp (r i).property
    exact hr (Sum.inr ⟨_,H⟩) HC
  have hRank (i : Fin 6) : (ed (e i)).card=2 := by
    fin_cases i <;> first | apply hRankL | apply hRankR
  have hLL (i j : Fin 3) (H : i≠j) : Disjoint (ed (l i).val) (ed (l j).val) :=
    ha _ (hLA (l i).property) _ (hLA (l j).property) (fun F=>H (l.injective (Subtype.ext F)))
  have hRR (i j : Fin 3) (H : i≠j) : Disjoint (ed (r i).val) (ed (r j).val) :=
    hb _ (hRB (r i).property) _ (hRB (r j).property) (fun F=>H (r.injective (Subtype.ext F)))
  have hLR (i j : Fin 3) (H : ¬(i=j∨i.val=j.val+1)) : Disjoint (ed (l i).val) (ed (r j).val) := by
    by_contra hT
    exact H ((HR i j).mp (Finset.not_disjoint_iff_nonempty_inter.mp hT))
  have hRL (i j : Fin 3) (H : ¬(i=j∨i.val=j.val+1)) : Disjoint (ed (r j).val) (ed (l i).val) :=
    (hLR i j H).symm
  have hLN (i j : Fin 3) (H : i=j∨i.val=j.val+1) : ¬Disjoint (ed (l i).val) (ed (r j).val) :=
    Finset.not_disjoint_iff_nonempty_inter.mpr ((HR i j).mpr H)
  have hRN (i j : Fin 3) (H : i=j∨i.val=j.val+1) : ¬Disjoint (ed (r j).val) (ed (l i).val) :=
    fun F=>hLN i j H F.symm
  have hNear (i : Fin 5) : ¬Disjoint (ed (e i.castSucc)) (ed (e i.succ)) := by
    fin_cases i <;> first | (apply hLN <;> decide) | (apply hRN <;> decide)
  have hFar (i j : Fin 6) (HI : i.val+1<j.val) : Disjoint (ed (e i)) (ed (e j)) := by
    fin_cases i <;> fin_cases j <;> norm_num at HI
    all_goals first | (apply hLL <;> decide) | (apply hRR <;> decide) |
      (apply hLR <;> decide) | (apply hRL <;> decide)
  obtain ⟨v,hv,hPhys⟩ := six_link_edges_are_ground_path (ed∘e) hRank hNear hFar
  change (∀ i : Fin 6,ed (e i)={v i.castSucc,v i.succ}) at hPhys
  have he : Function.Injective e := by
    intro i j H
    have hi₁ : v i.castSucc∈ed (e j) := by rw [← H,hPhys]; simp
    have hi₂ : v i.succ∈ed (e j) := by rw [← H,hPhys]; simp
    rw [hPhys,Finset.mem_insert,Finset.mem_singleton] at hi₁ hi₂
    apply Fin.ext
    rcases hi₁ with H₀|H₀ <;> rcases hi₂ with H₁|H₁
    all_goals
      have H₂ := congrArg Fin.val (hv H₀)
      have H₃ := congrArg Fin.val (hv H₁)
      simp at H₂ H₃
      omega
  let G := groundTwoGraph ed
  have hAdj (i : Fin 6) : G.Adj (v i.castSucc) (v i.succ) :=
    ⟨fun H=>by have F:=congrArg Fin.val (hv H); simp at F,
      e i,hPhys i⟩
  have hReach (i : Fin 7) : G.Reachable (v 0) (v i) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih => exact ih.trans (hAdj i).reachable
  let D := G.connectedComponentMk (v 0)
  let w (i : Fin 7) : D.supp := ⟨v i,(D.mem_supp_iff _).mpr (ConnectedComponent.sound (hReach i)).symm⟩
  have hw : Function.Injective w := fun _ _ H=>hv (congrArg Subtype.val H)
  have hAdj' (i : Fin 6) : (groundTwoComponent ed D).Adj (w i.castSucc) (w i.succ) := hAdj i
  obtain ⟨p,hP,hE⟩ := indexed_chain_walk (groundTwoComponent ed D) 6 w hAdj'
  refine ⟨l,r,he,HR,D,w,p,hw,?_ ,fun i=>⟨hPhys i,hE i⟩⟩
  apply (Walk.isPath_def p).mpr
  rw [hP]
  exact List.nodup_ofFn.mpr hw

#print axioms actual_B6_has_ordered_physical_path
end
end FKS
