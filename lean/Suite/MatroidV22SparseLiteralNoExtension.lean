import Suite.MatroidV22SparseLiteralState

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse Eq. (5), with actual clipped weights, original
independence rings, and a literal new admissible state after deleting f. -/
theorem sparse_literal_equal_private_family_small
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,R c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1) (hX : ∀ c T,rankLoad x T≤R c T)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (S P : Finset E) (hS : ∀ c,R c S=S.card)
    (hOpt : ∀ T,(∀ c,R c T=T.card) → rankLoad q T≤rankLoad q S)
    (z : E→ℝ) (A : E→Finset E)
    (hz : SparseLiteralResidual R part loc x P z) (hA : SparseLiteralFamilies R part ordinary q k S P z A)
    (hMin : ∀ P' z' A',SparseLiteralResidual R part loc x P' z' →
      SparseLiteralFamilies R part ordinary q k S P' z' A' → P.card≤P'.card)
    (f : E) (hf : f∈P) (H : Finset E)
    (hClients : ∀ e∈H,∃ i,part i e=part i f ∧ ordinary (i,part i e) ∧
      ∀ c,c≠i → finiteContractRank (R c) P {e}=1)
    (hPrice : ∀ e∈H,q e=q f)
    (hLow : ∀ e∈H,∀ g∈S\P,rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)<k/5) :
    rankLoad z H<k-8*(k/1000) := by
  classical
  apply lt_of_not_ge
  intro hLarge
  let J := P.erase f
  have hJP : J⊆P := Finset.erase_subset _ _
  have hP (c : C) : R c P=P.card :=
    independent_rank_subsets (R c) (hr.cardLe c) (hr.step c) S P hA.sub (hS c)
  have hz1 (e : E) : 0≤z e ∧ z e≤1 := ⟨(hz.box e).1,(hz.box e).2.trans (hx e).2⟩
  have hzX (c : C) (T : Finset E) : rankLoad z T≤R c T :=
    (Finset.sum_le_sum (fun e _ => (hz.box e).2)).trans (hX c T)
  have hzP (c : C) (T : Finset E) (hT : T⊆(S\P).biUnion A) :
      rankLoad z T≤finiteContractRank (R c) P T := by
    apply hz.ranks c T
    intro e he
    obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp (hT he)
    exact hA.free g hg e heg c
  obtain ⟨_,hPair⟩ := sparse_literal_private_clients_price_and_pair R hr part loc hR h0 hm hs hc
    ordinary hOrd S P hA.sub hP A hA.disjoint q hq hA.price hOpt z hz1 hzX hzP k hk hK
    hExc hA.mass hA.near f hf H hClients hLow
  have hFree (e : E) (he : e∈H) (c : C) : finiteContractRank (R c) J {e}=1 := by
    obtain ⟨i,hi,ho,hRest⟩ := hClients e he
    exact sparse_remove_private_ordinary_pivot R hr part loc hR h0 ordinary hOrd P hP f e hf i hi ho hRest c
  have hF (c : C) : finiteContractRank (R c) J {f}=1 := by
    have hInd := independent_rank_subsets (R c) (hr.cardLe c) (hr.step c) P J hJP (hP c)
    have hUnion : ({f}:Finset E)∪J=P := by
      ext e
      simp only [J,Finset.mem_union,Finset.mem_singleton,Finset.mem_erase]
      by_cases he : e=f <;> simp [he,hf]
    unfold finiteContractRank
    rw [hUnion,hP c,hInd]
    change P.card-(P.erase f).card=1
    rw [Finset.card_erase_of_mem hf]
    have hNe := Finset.card_pos.mpr ⟨f,hf⟩
    omega
  have hNC (e : E) (he : e∈H) : e∈sparseOrdinaryNeighbors part ordinary f := by
    obtain ⟨i,hi,ho,_⟩ := hClients e he
    exact (sparse_mem_ordinary_neighbors part ordinary e f).mpr (Or.inr ⟨i,hi,by simpa [hi] using ho⟩)
  have hfCl (c : C) : finiteContractRank (R c) P {f}=0 := by
    unfold finiteContractRank
    rw [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hf),Nat.sub_self]
  let F := insert f H
  have hBlocked (e : E) (he : e∈F) : ¬∀ c,finiteContractRank (R c) P {e}=1 := by
    intro hp
    rcases Finset.mem_insert.mp he with hh|hh
    · subst e
      let c := Classical.choice (inferInstance : Nonempty C)
      have he := hp c
      rw [hfCl] at he
      contradiction
    · have hNM := (sparse_ordinary_neighbors_symm part ordinary e f).mp (hNC e hh)
      obtain ⟨c,_,hC,_⟩ := sparse_ordinary_neighbor_projected_contact
        R hr part loc hR h0 ordinary hOrd P e f hp hNM
      rw [hfCl] at hC
      contradiction
  have hExFree (e : E) (he : e∈H) (c : C) (ho : ¬ordinary (c,part c e)) :
      finiteContractRank (R c) P {e}=1 := by
    obtain ⟨i,_,hi,hRest⟩ := hClients e he
    exact hRest c (fun h => ho (h.symm ▸ hi))
  have hHNear := sparse_private_released_ordinary_neighborhood R hr part loc hR hm ordinary
    P J H hJP z (fun e => (hz.box e).1) hz.ranks hFree hExFree
    (fun e he a ha => hPair e he a ha (hPrice e he) (hPrice a ha)) (k/1000) (fun e _ => hExc e)
  obtain ⟨z',hz',hKeep,hRanks,hLoss⟩ := sparse_literal_shrink_residual R hr part loc hR h0 hm hs P J hJP
    x z (fun e => (hx e).1) hz.box hX hz.ranks
  have hKeepH (e : E) (he : e∈H) : z e≤z' e := hKeep e (fun c hc =>
    hExFree e he c (fun hh => (not_lt_of_ge
      (hOrd c (part c e) hh _ (fun a ha => (Finset.mem_filter.mp ha).2))) hc))
  have hMassF : k-8*(k/1000)≤rankLoad z' F :=
    (hLarge.trans (Finset.sum_le_sum hKeepH)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_insert _ _) (fun e _ _ => (hz' e).1))
  have hNearF (e : E) (he : e∈F) : k-9*(k/1000)≤
      rankLoad z' (sparseOrdinaryNeighbors part ordinary e∩F) := by
    rcases Finset.mem_insert.mp he with hh|hh
    · subst e
      have hLow := (hLarge.trans (Finset.sum_le_sum hKeepH)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (show H⊆sparseOrdinaryNeighbors part ordinary f∩F from fun e he =>
          Finset.mem_inter.mpr ⟨hNC e he,Finset.mem_insert_of_mem he⟩) (fun e _ _ => (hz' e).1))
      change k-8*(k/1000)≤rankLoad z' (sparseOrdinaryNeighbors part ordinary f∩F) at hLow
      linarith only [hLow,hk]
    · have hZ := hHNear e hh
      have hS : H∩sparseOrdinaryNeighbors part ordinary e⊆sparseOrdinaryNeighbors part ordinary e∩F :=
        fun a ha => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).2,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp ha).1⟩
      have hK' := (Finset.sum_le_sum (s := H∩sparseOrdinaryNeighbors part ordinary e)
        (fun a ha => hKeepH a (Finset.mem_inter.mp ha).1)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS (fun a _ _ => (hz' a).1))
      change rankLoad z (H∩sparseOrdinaryNeighbors part ordinary e)≤
        rankLoad z' (sparseOrdinaryNeighbors part ordinary e∩F) at hK'
      linarith only [hZ,hK',hLarge]
  let A' (g : E) := if g=f then F else A g
  have hOld (g : E) (hg : g∈S\J) (hgF : g≠f) : g∈S\P := by
    obtain ⟨hgs,hgJ⟩ := Finset.mem_sdiff.mp hg
    exact Finset.mem_sdiff.mpr ⟨hgs,fun hp => hgJ (Finset.mem_erase.mpr ⟨hgF,hp⟩)⟩
  have hFDis (g : E) (hg : g∈S\P) : Disjoint F (A g) := Finset.disjoint_left.mpr
    (fun e he hea => hBlocked e he (hA.free g hg e hea))
  have hA' : SparseLiteralFamilies R part ordinary q k S J z' A' := by
    refine ⟨hJP.trans hA.sub,?_,?_,?_,?_,?_,?_⟩
    · intro i hi j hj hn
      change Disjoint (A' i) (A' j)
      by_cases hif : i=f <;> by_cases hjf : j=f
      · exact (hn (hif.trans hjf.symm)).elim
      · simpa [A',hif,hjf] using hFDis j (hOld j hj hjf)
      · simpa [A',hif,hjf] using (hFDis i (hOld i hi hif)).symm
      · simpa [A',hif,hjf] using hA.disjoint (hOld i hi hif) (hOld j hj hjf) hn
    · intro g hg
      by_cases h : g=f
      · simp [A',h,F]
      · simpa [A',h] using hA.self g (hOld g hg h)
    · intro g hg e he c
      by_cases h : g=f
      · have heF : e∈F := by simpa [A',h] using he
        rcases Finset.mem_insert.mp heF with he|he
        · exact he.symm ▸ hF c
        · exact hFree e he c
      · have heA : e∈A g := by simpa [A',h] using he
        have hU := finite_contract_rank_antitone (R c) (hr.mono c) (hr.submod c) J P hJP {e}
        rw [hA.free g (hOld g hg h) e heA c] at hU
        have hh := hr.submod c ({e}:Finset E) J
        rw [hr.singleton] at hh
        unfold finiteContractRank at hU ⊢
        omega
    · intro g hg e he
      by_cases h : g=f
      · subst g
        have heF : e∈F := by simpa [A'] using he
        rcases Finset.mem_insert.mp heF with he|he
        · simp [he]
        · exact hPrice e he
      · exact hA.price g (hOld g hg h) e (by simpa [A',h] using he)
    · intro g hg
      by_cases h : g=f
      · simpa [A',h] using hMassF
      · have hg' := hOld g hg h
        simpa [A',h] using (hA.mass g hg').trans (Finset.sum_le_sum (s := A g)
          (fun e he => hKeep e (fun c _ => hA.free g hg' e he c)))
    · intro g hg e he
      by_cases h : g=f
      · have heF : e∈F := by simpa [A',h] using he
        simpa [A',h] using hNearF e heF
      · have hg' := hOld g hg h
        have heA : e∈A g := by simpa [A',h] using he
        simpa [A',h] using (hA.near g hg' e heA).trans (Finset.sum_le_sum
          (fun a ha => hKeep a (fun c _ => hA.free g hg' a (Finset.mem_inter.mp ha).2 c)))
  have hC := hMin J z' A' ⟨hz',hRanks,hLoss⟩ hA'
  change P.card≤(P.erase f).card at hC
  rw [Finset.card_erase_of_mem hf] at hC
  have hPos := Finset.card_pos.mpr ⟨f,hf⟩
  omega

#print axioms sparse_literal_equal_private_family_small
end
end MatroidBounds
