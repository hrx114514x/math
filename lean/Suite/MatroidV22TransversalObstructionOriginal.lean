import Suite.MatroidTransversalObstruction
import Suite.MatroidV22SparseMixedDirectRank

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Truncating any finite rank function at a positive constant preserves
the finite loopless rank axioms. -/
theorem sparse_truncated_rank_axioms {E I : Type} [DecidableEq E]
    (r : I→Finset E→ℕ) (hr : FiniteRankAxioms r) (d : ℕ) (hd : 0<d) :
    FiniteRankAxioms (fun i S => min d (r i S)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i; simp [hr.zero]
  · intro i S; exact (min_le_right _ _).trans (hr.cardLe i S)
  · intro i e; rw [hr.singleton,min_eq_right (by omega)]
  · intro i S T h; exact min_le_min_left _ (hr.mono i h)
  · intro i S T
    have h := hr.submod i S T
    have hUS := hr.mono i (Finset.subset_union_left : S⊆S∪T)
    have hUT := hr.mono i (Finset.subset_union_right : T⊆S∪T)
    have hIS := hr.mono i (Finset.inter_subset_left : S∩T⊆S)
    have hIT := hr.mono i (Finset.inter_subset_right : S∩T⊆T)
    omega

/-- The actual small-label rank-two example has a feasible uniform
fractional basis and no transversal restriction preserving this point.
The Hall inequalities are necessary for any fractional transversal
presentation, and the matching condition is literal. -/
theorem original_transversal_rank_two_obstruction (m : ℕ) (hm : 2≤m) :
    let E := Fin 3×Fin m
    let r (_ : Unit) (S : Finset E) := min 2 (S.image Prod.fst).card
    let x (_ : E) : ℝ := 2/(3*(m:ℝ))
    FiniteRankAxioms r ∧ x∈commonRankSet r ∧ rankLoad x Finset.univ=2 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : E→V→Prop),
      (∀ S : Finset E,rankLoad x S≤(Finset.univ.filter (fun v => ∃ a∈S,adj a v)).card) →
      (∀ S : Finset E,∀ f : E→V,Set.InjOn f (↑S : Set E) →
        (∀ a∈S,adj a (f a)) → r () S=S.card) → False := by
  classical
  dsimp only
  let E := Fin 3×Fin m
  let r (_ : Unit) (S : Finset E) := min 2 (S.image Prod.fst).card
  let x (_ : E) : ℝ := 2/(3*(m:ℝ))
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hx0 : 0<2/(3*(m:ℝ)) := by positivity
  have hClass (c : Fin 3) : rankLoad x ((Finset.univ : Finset E).filter (fun a => a.1=c))=2/3 := by
    let T := (Finset.univ : Finset E).filter (fun a => a.1=c)
    have hCard : T.card=m := by
      have hEq : T=(Finset.univ : Finset (Fin m)).image (fun a => (c,a)) := by
        ext a
        simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Prod.mk.injEq]
        exact ⟨fun h => ⟨a.2,Prod.ext h.symm rfl⟩,fun ⟨_,h⟩ => (congrArg Prod.fst h).symm⟩
      rw [hEq,Finset.card_image_of_injective _ (fun a b h => by injection h),Finset.card_univ,Fintype.card_fin]
    change (∑ _∈T,2/(3*(m:ℝ)))=2/3
    rw [Finset.sum_const,nsmul_eq_mul,hCard]
    field_simp <;> ring
  have hAll : rankLoad x Finset.univ=2 := by
    unfold rankLoad
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod]
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    change 3*(m:ℝ)*(2/(3*(m:ℝ)))=2
    field_simp <;> ring
  have hFeas : x∈commonRankSet r := by
    refine ⟨fun _ => hx0.le,?_⟩
    intro c S
    change rankLoad x S≤(min 2 (S.image Prod.fst).card:ℕ)
    rw [Nat.cast_min]
    apply le_min
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (f := x) (Finset.subset_univ S) (fun _ _ _ => hx0.le)).trans_eq hAll
    · have hFiber : rankLoad x S=∑ j∈S.image Prod.fst,rankLoad x (S.filter (fun a => a.1=j)) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ he => Finset.mem_image_of_mem Prod.fst he) x).symm
      rw [hFiber,show ((S.image Prod.fst).card:ℝ)=∑ _∈S.image Prod.fst,(1:ℝ) by simp]
      apply Finset.sum_le_sum
      intro j _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter (fun a : E => a.1=j) (Finset.subset_univ S))
          (fun _ _ _ => hx0.le)
      exact hle.trans ((hClass j).trans_le (by norm_num))
  refine ⟨sparse_truncated_rank_axioms _ (sparse_resolved_slot_rank_axioms (Prod.fst : E→Fin 3)) 2
    (by omega),hFeas,hAll,?_⟩
  intro V _ _ adj hHall hMatch
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  apply MatroidTransversalObstruction.no_presentation i j (by
    intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega)
    (fun c a v => adj (c,a) v)
  · intro c a
    have hH := hHall {(c,a)}
    apply Classical.byContradiction
    intro h
    have hE : (Finset.univ.filter (fun v => ∃ e∈({(c,a)}:Finset E),adj e v))=(∅:Finset V) := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨e,he,ha⟩ := (Finset.mem_filter.mp hv).2
      have he' := Finset.mem_singleton.mp he
      exact h ⟨v,he' ▸ ha⟩
    rw [hE] at hH
    exact (not_le_of_gt hx0) (by simpa [rankLoad,x] using hH)
  · intro c a b u v hab hu hv
    apply Classical.byContradiction
    intro h
    let S : Finset E := {(c,a),(c,b)}
    let f (e : E) : V := if e=(c,a) then u else v
    have hneq : (c,a)≠(c,b) := fun hh => hab (congrArg Prod.snd hh)
    have hAdj (e : E) (he : e∈S) : adj e (f e) := by
      rcases Finset.mem_insert.mp he with rfl | he
      · simpa [f] using hu
      · have hh := Finset.mem_singleton.mp he; subst e
        simpa [f,Ne.symm hneq] using hv
    have hf : Set.InjOn f (↑S : Set E) := by
      intro e he g hg heg
      rcases Finset.mem_insert.mp he with he|he <;> rcases Finset.mem_insert.mp hg with hg|hg
      · exact he.trans hg.symm
      · have hh := Finset.mem_singleton.mp hg; rw [he,hh] at heg
        exact (h (by simpa [f,Ne.symm hneq] using heg)).elim
      · have hh := Finset.mem_singleton.mp he; rw [hh,hg] at heg
        exact (h (by simpa [f,Ne.symm hneq] using heg.symm)).elim
      · exact (Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hg).symm
    have hh := hMatch S f hf hAdj
    change min 2 (S.image Prod.fst).card=S.card at hh
    simp [S,hneq] at hh
  · intro c d v hcd hc hd
    let A := (Finset.univ : Finset E).filter (fun a => a.1=c)
    let B := (Finset.univ : Finset E).filter (fun a => a.1=d)
    have hD : Disjoint A B := Finset.disjoint_left.mpr (fun a ha hb =>
      hcd ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
    have hV : (Finset.univ.filter (fun v => ∃ e∈A∪B,adj e v))⊆({v}:Finset V) := by
      intro w hw
      obtain ⟨⟨j,a⟩,hj,hv⟩ := (Finset.mem_filter.mp hw).2
      rcases Finset.mem_union.mp hj with hj|hj
      · have he : j=c := (Finset.mem_filter.mp hj).2
        subst j
        exact Finset.mem_singleton.mpr (hc a w hv)
      · have he : j=d := (Finset.mem_filter.mp hj).2
        subst j
        exact Finset.mem_singleton.mpr (hd a w hv)
    have hh : rankLoad x (A∪B)≤(({v}:Finset V).card:ℝ) := (hHall (A∪B)).trans
      (by exact_mod_cast Finset.card_le_card hV)
    rw [show rankLoad x (A∪B)=rankLoad x A+rankLoad x B from Finset.sum_union hD,
      hClass c,hClass d,Finset.card_singleton] at hh
    norm_num at hh
  · intro u v w hu hv hw huv huw hvw
    let S : Finset E := {(0,i),(1,i),(2,i)}
    let f (e : E) : V := ![u,v,w] e.1
    have hS (e : E) (he : e∈S) : e.2=i := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with h|h|h <;> exact congrArg Prod.snd h
    have hInj : Function.Injective (fun z : Fin 3 => ![u,v,w] z) := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
    have hf : Set.InjOn f (↑S : Set E) := fun a ha b hb he => Prod.ext (hInj he) ((hS a ha).trans (hS b hb).symm)
    have hAdj (e : E) (he : e∈S) : adj e (f e) := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> assumption
    have h := hMatch S f hf hAdj
    have hC : S.card=3 := by
      have h01 : ((0:Fin 3),i)≠((1:Fin 3),i) := fun h => (by decide : (0:Fin 3)≠1) (congrArg Prod.fst h)
      have h02 : ((0:Fin 3),i)≠((2:Fin 3),i) := fun h => (by decide : (0:Fin 3)≠2) (congrArg Prod.fst h)
      have h12 : ((1:Fin 3),i)≠((2:Fin 3),i) := fun h => (by decide : (1:Fin 3)≠2) (congrArg Prod.fst h)
      simp [S,h01,h02,h12]
    change min 2 (S.image Prod.fst).card=S.card at h
    omega

#print axioms sparse_truncated_rank_axioms
#print axioms original_transversal_rank_two_obstruction
end
end MatroidBounds
