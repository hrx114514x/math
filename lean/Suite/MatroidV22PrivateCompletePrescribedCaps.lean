import Suite.MatroidV22SparseContractDirectSum

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Exact_sparse/Private Slots §6: once post-clipping candidate masses
are large enough, complete the literal prescribed set in the original
direct-sum ranks. No transversal oracle is supplied. -/
theorem private_complete_prescribed_from_caps
    (groups : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (N : E→Finset E) (hSym : ∀ a b,a∈N b ↔ b∈N a)
    (hContact : ∀ g∈groups,∀ h∈groups,g≠h → ∀ a∈A g,∀ b∈A h,
      ∀ c,part c a=part c b → ordinary (c,part c a) → a∈N b)
    (L : Finset E) (hL : ∀ c,R c L=L.card)
    (z : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤1)
    (hFeas : ∀ c S,rankLoad z S≤finiteContractRank (R c) L S)
    (D k₀ : ℝ) (hD0 : 0≤D) (hk₀ : 0≤k₀)
    (hD : ∀ e∈groups.biUnion A,rankLoad z (N e)≤D)
    (hExc : ∀ e∈groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 e=p.2 ∧ ¬ordinary p)).card:ℝ)≤k₀)
    (hMass : ∀ g∈groups,2*(1+D+k₀)≤rankLoad z (A g)) :
    ∃ S : Finset E,S⊆groups.biUnion A ∧ Disjoint S L ∧
      (∀ c,R c (S∪L)=(S∪L).card) ∧ ∀ g∈groups,(S∩A g).card=1 := by
  classical
  let A' (g : G) := (A g).filter (fun e => 0<z e)
  have hA' : (groups.biUnion A')⊆groups.biUnion A :=
    Finset.biUnion_subset.mpr (fun g hg => (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem _ hg))
  have hDis' : Set.PairwiseDisjoint (↑groups : Set G) A' :=
    fun i hi j hj hn => Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hDis hi hj hn))
  have hM (g : G) (hg : g∈groups) : 2*(1+D+k₀)≤rankLoad z (A' g) := by
    have he : rankLoad z (A' g)=rankLoad z (A g) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hN
      apply le_antisymm _ (hz e).1
      exact le_of_not_gt (fun h => hN (Finset.mem_filter.mpr ⟨he,h⟩))
    rw [he]
    exact hMass g hg
  let J (p : C×B) := L.filter (fun e => part p.1 e=p.2)
  let loc' (p : C×B) := finiteContractRank (loc p) (J p)
  let R' (c : C) := finiteContractRank (R c) L
  obtain ⟨h0',hm',hs',hc',hOrd'⟩ :=
    sparse_contracted_component_rank_axioms loc hm hs hc J ordinary part hOrd
  obtain ⟨S,hS,hInd,hCnt⟩ := private_residual_group_representatives groups A' hDis'
    part loc' R' (sparse_contract_direct_sum_exact part loc R hR hm L)
    h0' hm' hs' hc' ordinary hOrd' N hSym
    (fun g hg h hh hn a ha b hb => hContact g hg h hh hn a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    z hz hFeas D k₀ hD0 hk₀
    (fun e he => hD e (hA' he)) (fun e he => hExc e (hA' he)) hM
  have hPos (e : E) (he : e∈S) : 0<z e := by
    obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp (hS he)
    exact (Finset.mem_filter.mp he).2
  have hSL : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro e he hEL
    let c₀ : C := Classical.choice inferInstance
    have hEq : finiteContractRank (R c₀) L {e}=0 := by
      unfold finiteContractRank
      rw [show ({e}:Finset E)∪L=L from Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hEL)]
      exact Nat.sub_self _
    have h := hFeas c₀ {e}
    rw [hEq] at h
    have hh : z e≤0 := by simpa [rankLoad] using h
    exact (not_le_of_gt (hPos e he)) hh
  refine ⟨S,hS.trans hA',hSL,?_,?_⟩
  · intro c
    have hr := hInd c
    change R c (S∪L)-R c L=S.card at hr
    have hLow : R c L≤R c (S∪L) := by
      rw [hR c L,hR c (S∪L)]
      exact Finset.sum_le_sum (fun b _ => hm (c,b)
        (Finset.filter_subset_filter _ Finset.subset_union_right))
    rw [hL c] at hr hLow
    rw [Finset.card_union_of_disjoint hSL]
    omega
  · intro g hg
    have he : S∩A g=S∩A' g := by
      ext e
      simp only [A',Finset.mem_filter,Finset.mem_inter]
      exact ⟨fun h => ⟨h.1,h.2,hPos e h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [he]
    exact hCnt g hg

#print axioms private_complete_prescribed_from_caps
end
end MatroidBounds
