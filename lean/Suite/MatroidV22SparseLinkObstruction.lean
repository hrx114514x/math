import Suite.MatroidV22SparseChainLink

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

/-- The finite deletion/link obstruction recurrence. If removing a
minimal forbidden face fills the cycle, its fixed-face component is a
nonboundary cycle in the genuine link. This is the chain-level
hyperedge explosion step. -/
theorem sparse_deletion_link_obstruction
    (valid relaxed : Finset E→Prop)
    (hDown : ∀ A B,A⊆B → relaxed B → relaxed A)
    (B : Finset E) (hRel : ∀ T,valid T ↔ relaxed T ∧ ¬B⊆T)
    (n : ℕ) (z : SparseFaceChain E) (h : sparseUnfilledCycle valid n z) :
    sparseUnfilledCycle relaxed n z ∨
      ∃ m q,m+B.card=n+1 ∧
        sparseUnfilledCycle (fun T => Disjoint T B ∧ relaxed (T∪B)) m q := by
  classical
  obtain ⟨hZ,hbd,hNo⟩ := h
  have hz' (T : Finset E) (ht : z T≠0) : relaxed T ∧ T.card=n :=
    ⟨((hRel T).mp (hZ T ht).1).1,(hZ T ht).2⟩
  by_cases hF : ∃ w : SparseFaceChain E,
      (∀ T,w T≠0 → relaxed T ∧ T.card=n+1) ∧ sparseFaceBoundary w=z
  · obtain ⟨w,hw,hBW⟩ := hF
    let q := sparseChainCut B w
    have hq : q≠0 := by
      intro hZero
      apply hNo w _ hBW
      intro T ht
      have hW := hw T ht
      exact ⟨(hRel T).mpr ⟨hW.1,fun hb => ht ((sparse_cut_zero_iff B w).mp hZero T hb)⟩,hW.2⟩
    have hqC (T : Finset E) (hT : q T≠0) :
        Disjoint T B ∧ relaxed (T∪B) ∧ T.card+B.card=n+1 := by
      have hd : Disjoint T B := by
        by_contra hh
        exact hT (by simp [q,sparseChainCut,hh])
      have ht : w (T∪B)≠0 := by simpa [q,sparseChainCut,hd] using hT
      have hW := hw _ ht
      exact ⟨hd,hW.1,(Finset.card_union_of_disjoint hd).symm.trans hW.2⟩
    have hPos : B.card≤n+1 := by
      have hEx : ∃ T,q T≠0 := by
        by_contra! hh
        exact hq (funext hh)
      obtain ⟨T,hT⟩ := hEx
      have hh := (hqC T hT).2.2
      omega
    let m := n+1-B.card
    have hm : m+B.card=n+1 := by dsimp [m]; omega
    have hQ0 : sparseFaceBoundary q=0 := by
      unfold q
      rw [← sparse_cut_boundary,hBW]
      apply (sparse_cut_zero_iff B z).mpr
      intro T hT
      by_contra hz
      exact ((hRel T).mp (hZ T hz).1).2 hT
    refine Or.inr ⟨m,q,hm,fun T hT => ?_,hQ0,?_⟩
    · obtain ⟨hD,hV,he⟩ := hqC T hT
      exact ⟨⟨hD,hV⟩,by omega⟩
    · intro c hc hb
      let d := sparseChainLift B c
      have hD (T : Finset E) (hT : d T≠0) : relaxed T ∧ T.card=(n+1)+1 := by
        have hsub : B⊆T := by
          by_contra h
          exact hT (by simp [d,sparseChainLift,h])
        have hN : c (T\B)≠0 := by simpa [d,sparseChainLift,hsub] using hT
        have hC := hc _ hN
        have hEq : (T\B)∪B=T := Finset.sdiff_union_of_subset hsub
        have hCard := Finset.card_union_of_disjoint hC.1.1
        rw [hEq,hC.2] at hCard
        exact ⟨hEq ▸ hC.1.2,by omega⟩
      have hDg : d∈sparseFaceSupport (fun _ => ()) relaxed ({()}:Finset Unit) ((n+1)+1) := by
        intro T hT
        refine ⟨(hD T hT).1,(hD T hT).2,?_⟩
        intro u _
        exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
      have hBg := sparse_boundary_support relaxed hDown (fun _ => ()) {()} (n+1) d hDg
      let w' := w+sparseFaceBoundary d
      have hCut : sparseChainCut B w'=0 := by
        have hl : sparseChainCut B d=c :=
          sparse_cut_lift B c (fun T hT => (hc T hT).1.1)
        unfold w'
        rw [sparse_cut_add,sparse_cut_boundary,hl,hb]
        exact sparse_modtwo_chain_self_add q
      have hw'Supp (T : Finset E) (hT : w' T≠0) : valid T ∧ T.card=n+1 := by
        have ht : relaxed T ∧ T.card=n+1 := by
          by_cases hW : w T=0
          · have hC : sparseFaceBoundary d T≠0 := by
              intro he
              exact hT (by simp [w',hW,he])
            exact ⟨(hBg T hC).1,(hBg T hC).2.1⟩
          · exact hw T hW
        exact ⟨(hRel T).mpr ⟨ht.1,fun h => hT ((sparse_cut_zero_iff B w').mp hCut T h)⟩,ht.2⟩
      have hBw' : sparseFaceBoundary w'=z := by
        unfold w'
        rw [map_add,hBW,sparse_face_boundary_square,add_zero]
      exact hNo w' hw'Supp hBw'
  · refine Or.inl ⟨hz',hbd,?_⟩
    intro w hw hb
    exact hF ⟨w,hw,hb⟩

#print axioms sparse_deletion_link_obstruction
end
end MatroidBounds
