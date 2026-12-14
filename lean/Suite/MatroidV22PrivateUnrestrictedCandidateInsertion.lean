import Suite.MatroidV22PrivateSecondCandidateClip
import Suite.MatroidV22PrivateCompletePrescribedCaps
import Suite.MatroidV22SparseNestedContraction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Actual localization insertion of an unrestricted prescribed label:
it can be in arbitrary-rank summands in every color. Only the
candidate chosen from a uniquely overcharged group is required to
have few exceptional colors. -/
theorem private_unrestricted_candidate_insertion
    (groups : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (N : E→Finset E) (hSym : ∀ a b,a∈N b ↔ b∈N a)
    (hContact : ∀ g∈groups,∀ h∈groups,g≠h → ∀ a∈A g,∀ b∈A h,
      ∀ c,part c a=part c b → ordinary (c,part c a) → a∈N b)
    (e : E) (he : ∀ c,R c {e}=1)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ c S,rankLoad x S≤R c S)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hD : ∀ a∈groups.biUnion A,rankLoad x (N a)≤9*(k/1000))
    (hExc : ∀ a∈groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (hOrdCost : ∀ g∈groups,∀ a∈A g,rankLoad x ((Finset.univ\A g).filter
      (fun b => ∃ c,part c b=part c a ∧ ordinary (c,part c a)))≤9*(k/1000))
    (hMass : ∀ g∈groups,k-8*(k/1000)≤rankLoad x (A g))
    (hCompatible : ∀ g∈groups,∃ a∈A g,∀ c,R c {e,a}=2) :
    ∃ S : Finset E,S⊆groups.biUnion A ∧ e∉S ∧
      (∀ c,R c (insert e S)=(insert e S).card) ∧ ∀ g∈groups,(S∩A g).card=1 := by
  classical
  let h := k/1000
  have hR0 (c : C) : R c ∅=0 := by rw [hR c]; simp [h0]
  have hRMon (c : C) {S T : Finset E} (h : S⊆T) : R c S≤R c T := by
    rw [hR c S,hR c T]
    exact Finset.sum_le_sum (fun b _ => hm (c,b) (Finset.filter_subset_filter _ h))
  have hRCard (c : C) (S : Finset E) : R c S≤S.card := by
    rw [hR c]
    apply (Finset.sum_le_sum (fun b _ => hc (c,b) _)).trans
    simpa using (Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) (part c)).le
  have hRSub (c : C) (S T : Finset E) : R c (S∪T)+R c (S∩T)≤R c S+R c T := by
    simp only [hR c,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have hu : (S∪T).filter (fun e => part c e=b)=
        S.filter (fun e => part c e=b)∪T.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_union]; tauto
    have hi : (S∩T).filter (fun e => part c e=b)=
        S.filter (fun e => part c e=b)∩T.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_inter]; tauto
    rw [hu,hi]
    exact hs (c,b) _ _
  obtain ⟨z,hz,hLocal,hCost⟩ := sparse_insertion_actual_rank_clipping
    (Finset.univ : Finset C) R (fun _ => ∅) (fun _ => {e}) hRMon hRSub hRCard x
    (fun a => (hx a).1) (fun c S => by simpa [finiteContractRank,hR0] using hFeas c S)
  have hzRank (c : C) (S : Finset E) : rankLoad z S≤finiteContractRank (R c) {e} S := by
    simpa using hLocal c (Finset.mem_univ c) S
  let δ (a : E) := x a-z a
  have hδ (a : E) : 0≤δ a := sub_nonneg.mpr (hz a).2
  have hTotal : (∑ a : E,δ a)≤k := by
    unfold δ
    rw [Finset.sum_sub_distrib]
    simpa [rankLoad,hK,nsmul_eq_mul] using hCost
  have hEnough (w : E→ℝ) (W : Finset G) (hW : W⊆groups)
      (hw : ∀ a,w a≤x a)
      (hLoss : ∀ g∈W,(∑ a∈A g,(x a-w a))≤3*k/5) :
      ∀ g∈W,2*(1+9*h+h)≤rankLoad w (A g) := by
    intro g hg
    have ha := hMass g (hW hg)
    have hb := hLoss g hg
    rw [Finset.sum_sub_distrib] at hb
    dsimp [h]
    change rankLoad x (A g)-rankLoad w (A g)≤3*k/5 at hb
    linarith only [ha,hb,hk]
  by_cases hAll : ∀ g∈groups,(∑ a∈A g,δ a)≤3*k/5
  · obtain ⟨S,hS,hSL,hInd,hCount⟩ := private_complete_prescribed_from_caps groups A hDis part loc R hR hm hs hc
      ordinary hOrd N hSym hContact {e} (fun c => by simpa using he c) z
      (fun a => ⟨(hz a).1,(hz a).2.trans (hx a).2⟩) hzRank
      (9*h) h (by unfold h; positivity) (by unfold h; positivity)
      (fun a ha => (Finset.sum_le_sum (fun b _ => (hz b).2)).trans (hD a ha))
      (fun a ha => hExc a ha) (hEnough z groups Finset.Subset.rfl (fun a => (hz a).2) hAll)
    exact ⟨S,hS,fun hh => (Finset.disjoint_left.mp hSL) hh (Finset.mem_singleton_self _),
      fun c => by rw [show insert e S=S∪{e} by ext a; simp [or_comm]]; exact hInd c,hCount⟩
  · push_neg at hAll
    obtain ⟨g,hg,hBig⟩ := hAll
    obtain ⟨a,ha,haPair⟩ := hCompatible g hg
    let W := groups.erase g
    have hW : W⊆groups := Finset.erase_subset _ _
    have hWA : W.biUnion A⊆groups.biUnion A := Finset.biUnion_subset.mpr
      (fun j hj => Finset.subset_biUnion_of_mem _ (hW hj))
    let Jloc (p : C×B) := ({e}:Finset E).filter (fun a => part p.1 a=p.2)
    let loc' (p : C×B) := finiteContractRank (loc p) (Jloc p)
    let R' (c : C) := finiteContractRank (R c) {e}
    obtain ⟨h0',hm',hs',hc',_⟩ :=
      sparse_contracted_component_rank_axioms loc hm hs hc Jloc ordinary part hOrd
    obtain ⟨w,hw,hwRank,hwCost⟩ :=
      private_second_candidate_exceptional_clip part loc' R'
        (sparse_contract_direct_sum_exact part loc R hR hm {e}) h0' hm' hs' hc'
        ordinary a (A g) z (fun a => (hz a).1) hzRank h
        (hExc a (Finset.mem_biUnion.mpr ⟨g,hg,ha⟩))
        ((Finset.sum_le_sum (fun b _ => (hz b).2)).trans (hOrdCost g hg a ha))
    have hPairRank (c : C) : R c {e,a}=({e,a}:Finset E).card := by
      have hea : e≠a := by intro hh; subst a; have h := haPair c; simpa [he c] using h
      rw [haPair c,Finset.card_insert_of_not_mem (by simp [hea]),Finset.card_singleton]
    have hwRank' (c : C) (S : Finset E) : rankLoad w S≤finiteContractRank (R c) {e,a} S := by
      have hh := hwRank c S
      unfold R' at hh
      rw [sparse_nested_contraction_rank (R c) (fun _ _ h => hRMon c h),
        show ({e}:Finset E)∪{a}=({e,a}:Finset E) by ext u; simp] at hh
      exact hh
    have hSplit : (∑ a∈A g,δ a)+(∑ a∈Finset.univ\A g,δ a)=∑ a : E,δ a := by
      have hd : Disjoint (A g) ((Finset.univ : Finset E)\A g) :=
        Finset.disjoint_left.mpr (fun a ha hf => (Finset.mem_sdiff.mp hf).2 ha)
      rw [← Finset.sum_union hd,show (A g)∪((Finset.univ : Finset E)\A g)=Finset.univ by ext a; simp]
    have hLeft : (∑ a∈Finset.univ\A g,δ a)≤2*k/5 := by linarith only [hSplit,hTotal,hBig]
    have hOther (j : G) (hj : j∈W) : (∑ b∈A j,(x b-w b))≤3*k/5 := by
      have hn : j≠g := (Finset.mem_erase.mp hj).1
      have hAJ : A j⊆Finset.univ\A g := fun b hb =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.disjoint_left.mp (hDis (hW hj) hg hn)) hb⟩
      have hxL := Finset.sum_le_sum_of_subset_of_nonneg hAJ (fun b _ _ => hδ b)
      have hyL := Finset.sum_le_sum_of_subset_of_nonneg hAJ
        (fun b _ _ => sub_nonneg.mpr (hw b).2)
      have heq : (∑ b∈A j,(x b-w b))=(∑ b∈A j,δ b)+(∑ b∈A j,(z b-w b)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun b _ => by unfold δ; ring)
      dsimp [h] at hwCost
      linarith only [heq,hxL,hyL,hLeft,hwCost,hk]
    obtain ⟨S,hS,hSL,hInd,hCount⟩ := private_complete_prescribed_from_caps W A
      (fun i hi j hj hn => hDis (hW hi) (hW hj) hn) part loc R hR hm hs hc ordinary hOrd N hSym
      (fun i hi j hj hn => hContact i (hW hi) j (hW hj) hn) {e,a} hPairRank w
      (fun b => ⟨(hw b).1,(hw b).2.trans ((hz b).2.trans (hx b).2)⟩) hwRank'
      (9*h) h (by unfold h; positivity) (by unfold h; positivity)
      (fun b hb => (Finset.sum_le_sum (fun c _ => (hw c).2.trans (hz c).2)).trans
        (hD b (hWA hb)))
      (fun b hb => hExc b (hWA hb))
      (hEnough w W hW (fun b => (hw b).2.trans (hz b).2) hOther)
    have hea : e≠a := by
      intro hh
      have h' := haPair (Classical.choice (inferInstance : Nonempty C))
      rw [← hh] at h'
      simpa [he] using h'
    have hSet : insert e (insert a S)=S∪{e,a} := by
      ext j; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]; tauto
    refine ⟨insert a S,Finset.insert_subset (Finset.mem_biUnion.mpr ⟨g,hg,ha⟩)
      (hS.trans hWA),
      ?_,fun c => hSet.symm ▸ hInd c,?_⟩
    · intro hb
      rcases Finset.mem_insert.mp hb with h|h
      · exact hea h
      · exact (Finset.disjoint_left.mp hSL) h (Finset.mem_insert_self _ _)
    · intro j hj
      by_cases hjg : j=g
      · subst j
        have heq : insert a S∩A g={a} := by
          ext u
          simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          constructor
          · intro h
            rcases h.1 with hu|hu
            · exact hu
            · obtain ⟨j,hj,huA⟩ := Finset.mem_biUnion.mp (hS hu)
              exact ((Finset.disjoint_left.mp (hDis (hW hj) hg (Finset.mem_erase.mp hj).1)) huA h.2).elim
          · intro hh
            exact ⟨Or.inl hh,hh.symm ▸ ha⟩
        rw [heq,Finset.card_singleton]
      · have hNot : a∉A j := fun h => (Finset.disjoint_left.mp (hDis hg hj (fun h => hjg h.symm))) ha h
        have heq : insert a S∩A j=S∩A j := by
          ext u; simp only [Finset.mem_inter,Finset.mem_insert]
          exact ⟨fun h => ⟨h.1.resolve_left (fun hu => hNot (hu ▸ h.2)),h.2⟩,
            fun h => ⟨Or.inr h.1,h.2⟩⟩
        rw [heq]
        exact hCount j (Finset.mem_erase.mpr ⟨hjg,hj⟩)

#print axioms private_unrestricted_candidate_insertion
end
end MatroidBounds
