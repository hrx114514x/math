import Suite.MatroidV22RainbowOnePercent
import Suite.MatroidV22SparseContractDirectSum
import Suite.MatroidV22SparseLiteralSlackIdentity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Given the post-test rainbow candidate sets, the topological choice
in local exceptional contractions lifts to the actual original ranks.
Ordinary blocks are treated by their real rank-one constraints. -/
theorem sparse_rainbow_actual_one_percent_insertion
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (S P L : Finset E) (hPS : P⊆S) (hL : L.card≤2)
    (hJ : commonRankIndependent r (P∪L))
    (groups : Finset G) (A : G→Finset E) (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (w : E→ℝ) (hw : ∀ e,0≤w e ∧ w e≤1)
    (hFeas : ∀ c T,(∀ a∈T,a∉actualRankClosure (r c) S) → rankLoad w T≤finiteContractRank (r c) S T)
    (hFree : ∀ a∈groups.biUnion A,∀ c,¬sparseActualOrdinary part loc (c,part c a) →
      a∉actualRankClosure (r c) S)
    (hAway : Disjoint (groups.biUnion A) (P∪L))
    (hNoHit : ∀ a∈groups.biUnion A,∀ b∈P∪L,∀ c,
      sparseActualOrdinary part loc (c,part c a) → part c a≠part c b)
    (N : E→Finset E) (hSym : ∀ a b,a∈N b ↔ b∈N a)
    (hContact : ∀ g∈groups,∀ j∈groups,g≠j → ∀ a∈A g,∀ b∈A j,∀ c,
      part c a=part c b → sparseActualOrdinary part loc (c,part c a) → a∈N b)
    (k H : ℝ) (hk : 1000≤k) (hH : 0≤H) (hHk : H≤k/100)
    (hD : ∀ e,rankLoad w (N e)≤5*H+1)
    (hExc : ∀ e,((Finset.univ.filter (fun p : C×B => part p.1 e=p.2 ∧
      ¬sparseActualOrdinary part loc p)).card:ℝ)≤H)
    (hMass : ∀ g∈groups,k/4-(5*H+1)≤rankLoad w (A g)) :
    ∃ T : Finset E,T⊆groups.biUnion A ∧ Disjoint T (P∪L) ∧
      commonRankIndependent r (T∪(P∪L)) ∧ ∀ g∈groups,(T∩A g).card=1 := by
  classical
  let J := P∪L
  let ord := sparseActualOrdinary part loc
  let summand (p : C×B) (T : Finset E) := T.filter (fun e => part p.1 e=p.2)
  let dom (p : C×B) := (groups.biUnion A∪L).filter (fun e => part p.1 e=p.2 ∧ ¬ord p)
  let w' (a : E) := if a∈L then 0 else w a
  have hw' (a : E) : 0≤w' a ∧ w' a≤w a := by by_cases h : a∈L <;> simp [w',h,(hw a).1]
  have hDom (p : C×B) (T : Finset E) (hT : T⊆dom p) :
      rankLoad w' T≤finiteContractRank (loc p) (summand p S) T := by
    let U := T\L
    have hu (a : E) (ha : a∈U) : a∈groups.biUnion A := by
      have h := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (Finset.mem_filter.mp (hT h.1)).1).resolve_right h.2
    have hPart (a : E) (ha : a∈U) : part p.1 a=p.2 :=
      (Finset.mem_filter.mp (hT (Finset.mem_sdiff.mp ha).1)).2.1
    have hS := hFeas p.1 U (fun a ha => by
      have hh := (Finset.mem_filter.mp (hT (Finset.mem_sdiff.mp ha).1))
      exact hFree a (hu a ha) p.1 ((hPart a ha).symm ▸ hh.2.2))
    have hSum := sparse_contract_direct_sum_exact part loc r hR hm S p.1 U
    have hW : rankLoad w' T=rankLoad w U := by
      unfold rankLoad
      dsimp only [U]
      rw [Finset.sdiff_eq_filter,Finset.sum_filter]
      exact Finset.sum_congr rfl (fun a _ => by by_cases h : a∈L <;> simp [w',h])
    rw [hW]
    rw [hSum,Finset.sum_eq_single p.2] at hS
    · have he : U.filter (fun a => part p.1 a=p.2)=U := Finset.filter_true_of_mem hPart
      rw [he] at hS
      exact hS.trans (by
        change (_:ℝ)≤_
        exact_mod_cast (Nat.sub_le_sub_right (hm p
          (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl)) (loc p (summand p S))))
    · intro b _ hn
      have he : U.filter (fun a => part p.1 a=b)=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro a ha
        exact hn ((Finset.mem_filter.mp ha).2.symm.trans (hPart a (Finset.mem_filter.mp ha).1))
      simp [he,finiteContractRank]
    · simp
  have hDomCount (e : E) : ((Finset.univ.filter (fun p : C×B => e∈dom p)).card:ℝ)≤H := by
    have he : (Finset.univ.filter (fun p : C×B => e∈dom p))⊆
        Finset.univ.filter (fun p : C×B => part p.1 e=p.2 ∧ ¬ord p) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2⟩
    have hC' : (((Finset.univ : Finset (C×B)).filter (fun p => e∈dom p)).card:ℝ)≤
        (((Finset.univ : Finset (C×B)).filter (fun p => part p.1 e=p.2 ∧ ¬ord p)).card:ℝ) := by
      exact_mod_cast Finset.card_le_card he
    exact hC'.trans (hExc e)
  obtain ⟨T,hGraph,hRank,hT,hOne⟩ := sparse_rainbow_one_percent_representatives groups A loc
    (fun p => summand p S) L dom N hSym hm hs hc w'
    (fun a => ⟨(hw' a).1,(hw' a).2.trans (hw a).2⟩) hDom k H hk hH hHk hL
    (fun a => (Finset.sum_le_sum (fun e _ => (hw' e).2)).trans (hD a)) hDomCount hDis
    (fun g hg => (hMass g hg).trans_eq (Finset.sum_congr rfl (fun a ha => by
      have hn : a∉L := fun he => Finset.disjoint_left.mp hAway
        (Finset.mem_biUnion.mpr ⟨g,hg,ha⟩) (Finset.mem_union_right _ he)
      simp [w',hn])).symm)
  have hTJ : Disjoint T J := Finset.disjoint_of_subset_left hT hAway
  have hJloc (c : C) (b : B) : loc (c,b) (summand (c,b) J)=(summand (c,b) J).card := by
    have hTotal : (∑ b : B,(summand (c,b) J).card)=J.card := by
      simpa [summand] using Finset.sum_card_fiberwise_eq_card_filter J (Finset.univ : Finset B) (part c)
    have h := hJ c
    rw [hR c J,← hTotal] at h
    apply le_antisymm (hc _ _)
    apply le_of_not_gt
    intro hn
    have hh := Finset.sum_lt_sum (s := (Finset.univ : Finset B))
      (fun b' _ => hc (c,b') (summand (c,b') J)) ⟨b,Finset.mem_univ _,hn⟩
    exact (lt_irrefl _) (h ▸ hh)
  have hLoc (c : C) (b : B) :
      loc (c,b) (summand (c,b) (T∪J))=(summand (c,b) (T∪J)).card := by
    let U := summand (c,b) T
    let I := summand (c,b) J
    have hIU : Disjoint U I :=
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hTJ))
    have hSum : summand (c,b) (T∪J)=U∪I := by
      ext a
      simp only [summand,U,I,Finset.mem_filter,Finset.mem_union]
      tauto
    rw [hSum,Finset.card_union_of_disjoint hIU]
    by_cases ho : ord (c,b)
    · have hU : U.card≤1 := by
        apply Finset.card_le_one.mpr
        intro a ha b' hb
        have hat := (Finset.mem_filter.mp ha).1
        have hbt := (Finset.mem_filter.mp hb).1
        obtain ⟨g,hg,hga⟩ := Finset.mem_biUnion.mp (hT hat)
        obtain ⟨g',hg',hgb⟩ := Finset.mem_biUnion.mp (hT hbt)
        by_cases h : g=g'
        · subst g'
          exact Finset.card_le_one.mp (le_of_eq (hOne g hg))
            _ (Finset.mem_inter.mpr ⟨hat,hga⟩) _ (Finset.mem_inter.mpr ⟨hbt,hgb⟩)
        · have hh : part c a=part c b' := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          have hO : ord (c,part c a) := (Finset.mem_filter.mp ha).2.symm ▸ ho
          apply Classical.byContradiction
          intro hne
          exact hGraph a hat b' hbt hne (hContact g hg g' hg' h a hga b' hgb c hh hO)
      by_cases hN : U.Nonempty
      · obtain ⟨a,ha⟩ := hN
        have hE : U={a} := by
          ext e
          exact ⟨fun he => Finset.mem_singleton.mpr (Finset.card_le_one.mp hU _ he _ ha),
            fun he => (Finset.mem_singleton.mp he).symm ▸ ha⟩
        have hE' : I=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro b' hb'
          have hp := (Finset.mem_filter.mp ha).2
          exact hNoHit a (hT (Finset.mem_filter.mp ha).1) b' (Finset.mem_filter.mp hb').1 c
            (hp.symm ▸ ho) (hp.trans (Finset.mem_filter.mp hb').2.symm)
        have hS' : loc (c,b) {a}=1 := by
          have rr := direct_sum_same_part_rank (part c) (fun j => loc (c,j)) (r c) (hR c)
            (fun b => h0 (c,b)) {a} b (fun e he =>
              (Finset.mem_singleton.mp he).symm ▸ (Finset.mem_filter.mp ha).2)
          exact rr.symm.trans (hr.singleton c a)
        simp [hE,hE',hS']
      · have hN' := Finset.not_nonempty_iff_eq_empty.mp hN
        simpa only [hN',Finset.empty_union,Finset.card_empty,zero_add] using hJloc c b
    · have hU : T∩dom (c,b)=U := by
        ext a
        simp only [dom,U,summand,Finset.mem_inter,Finset.mem_filter,ho,not_false_eq_true,and_true]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Finset.mem_union_left _ (hT h.1),h.2⟩⟩
      have hL' : L∩dom (c,b)⊆summand (c,b) L := fun a ha =>
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ha).1,(Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2.1⟩
      have hSub : I⊆summand (c,b) S∪summand (c,b) L := by
        intro a ha
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp ha with h|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hPS h,hb⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hb⟩)
      have hCap : finiteContractRank (loc (c,b)) I U≤U.card := by
        have h := hs (c,b) U I
        have hh := hc (c,b) U
        unfold finiteContractRank
        omega
      -- The one-percent representative construction contracts all of L
      -- in an exceptional block, even if L is outside the tested domain.
      have hLdom : L∩dom (c,b)=summand (c,b) L := by
        -- This equality is not generally true for the tested domain.
        -- The external prescribed labels must be included in that domain.
        ext a
        simp only [dom,summand,Finset.mem_inter,Finset.mem_filter,ho,not_false_eq_true,and_true]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Finset.mem_union_right _ h.1,h.2⟩⟩
      have h := hRank (c,b)
      rw [hU,hLdom] at h
      have hLower := finite_contract_rank_antitone (loc (c,b)) (hm _) (hs _) I
        (summand (c,b) S∪summand (c,b) L) hSub U
      rw [h] at hLower
      have he := le_antisymm hCap hLower
      unfold finiteContractRank at he
      have hh := hm (c,b) (show I⊆U∪I from Finset.subset_union_right)
      have hi := hJloc c b
      change loc (c,b) I=I.card at hi
      omega
  refine ⟨T,hT,hTJ,?_,hOne⟩
  intro c
  unfold commonRankIndependent at *
  rw [hR]
  calc
    _ = ∑ b : B,(summand (c,b) (T∪J)).card := Finset.sum_congr rfl (fun b _ => hLoc c b)
    _ = _ := by simpa [summand] using Finset.sum_card_fiberwise_eq_card_filter (T∪J) (Finset.univ : Finset B) (part c)

#print axioms sparse_rainbow_actual_one_percent_insertion
end
end MatroidBounds
