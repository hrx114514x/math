import Suite.MatroidV22RainbowPassingInsertion
import Suite.MatroidV22RainbowPassing
import Suite.MatroidV22SparsePrivatePivotRelease

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The original rainbow assignment from the unique failing group,
including the actual optional two-label rank exchanges. -/
theorem sparse_rainbow_actual_assignment
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (S P G : Finset E) (hS : commonRankIndependent r S) (hP : P⊆S) (hG : G⊆S\P)
    (A : E→Finset E) (hDis : Set.PairwiseDisjoint (↑G : Set E) A)
    (anchor : E→C)
    (x q w : E→ℝ) (hx : x∈commonRankSet r) (hw : ∀ e,0≤w e ∧ w e≤x e)
    (hq : ∀ e,0<q e) (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S)
    (hFam : ∀ g∈G,∀ a∈A g,a∉S ∧ q a=q g ∧
      sparseActualOrdinary part loc (anchor a,part (anchor a) g) ∧
      part (anchor a) a=part (anchor a) g ∧
      (∀ c,c≠anchor a → a∉actualRankClosure (r c) S))
    (hFeas : ∀ c T,(∀ a∈T,a∉actualRankClosure (r c) S) → rankLoad w T≤finiteContractRank (r c) S T)
    (k H : ℝ) (hk : 1000≤k) (hK : (Fintype.card C:ℝ)=k) (hH : 0≤H) (hHk : H≤k/100)
    (hExc : ∀ e,((Finset.univ.filter (fun p : C×B => part p.1 e=p.2 ∧
      ¬sparseActualOrdinary part loc p)).card:ℝ)≤H)
    (hMass : ∀ g∈G,k-4*H≤rankLoad w (A g))
    (hDegree : ∀ g∈G,∀ a∈A g,rankLoad w
      (sparseOrdinaryNeighbors part (sparseActualOrdinary part loc) a\A g)≤5*H+1)
    (hRest : P∪G=S)
    (e : E) (heS : e∉S) (heP : ∀ c,finiteContractRank (r c) P {e}=1) :
    ∃ f∈G,q e≤q f ∧
      (∃ c,finiteContractRank (r c) P {e,f}≤1) ∧
      (∀ a∈A f,∃ c,finiteContractRank (r c) P {e,a}≤1) := by
  classical
  let ord := sparseActualOrdinary part loc
  let N := sparseOrdinaryNeighbors part ord
  let pass (g : E) := (A g).filter (sparseRainbowPass r part S anchor e)
  let bad := G.filter (fun g => rankLoad w (pass g)<k/4)
  have hk0 : 0<k := by linarith
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hPind : commonRankIndependent r P := fun c =>
    independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hP (hS c)
  have hW (a : E) : 0≤w a ∧ w a≤1 := by
    refine ⟨(hw a).1,(hw a).2.trans ?_⟩
    let c : C := Classical.choice inferInstance
    have h := hx.2 c {a}
    rw [hr.singleton c a] at h
    simpa [rankLoad] using h
  have hSubS : G⊆S := hG.trans Finset.sdiff_subset
  have hPG : Disjoint P G := Finset.disjoint_left.mpr (fun f hp hg => (Finset.mem_sdiff.mp (hG hg)).2 hp)
  have hAnchorCap (c : C) :
      rankLoad w ((G.biUnion A).filter (fun a => c=anchor a ∧ part c a=part c e))≤1 := by
    let T := (G.biUnion A).filter (fun a => c=anchor a ∧ part c a=part c e)
    by_cases hn : T.Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨ha',hca,he⟩ := Finset.mem_filter.mp ha
      obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha'
      have h := hFam g hg a hag
      have ho : ord (c,part c a) := hca.symm ▸ (h.2.2.2.1.symm ▸ h.2.2.1)
      have hSub : T⊆sparseOrdinaryFiber part ord c e := fun b hb =>
        (sparse_mem_ordinary_fiber part ord _ _ _).mpr ⟨he ▸ ho,(Finset.mem_filter.mp hb).2.2⟩
      exact (Finset.sum_le_sum (s := T) (fun b _ => (hw b).2)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hSub (fun b _ _ => hx.1 b)).trans
          (sparse_ordinary_fiber_unit r part loc hR h0 ord hOrd x hx.2 c e))
    · change rankLoad w T≤1
      simp [Finset.not_nonempty_iff_eq_empty.mp hn,rankLoad]
  have hPassBudget := sparse_rainbow_passing_group_unique r hr S G A hDis w (fun a => (hw a).1)
    anchor (fun c a => part c a=part c e) e
    (fun c T _ hNo => hFeas c T (fun a ha => by
      obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp (‹T⊆G.biUnion A› ha)
      exact (hFam g hg a ha').2.2.2.2 c (hNo a ha)))
    (fun a ha c hc => by
      obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
      exact (hFam g hg a ha').2.2.2.2 c hc)
    (fun a ha he => by
      obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
      have h := hFam g hg a ha'
      exact (Finset.mem_filter.mp (sparse_ordinary_hit_is_blocked r hr part loc hR h0
        ord hOrd S (anchor a) g (hSubS hg) e ((sparse_mem_ordinary_fiber part ord _ _ _).mpr
          ⟨h.2.2.1,he.symm.trans h.2.2.2.1⟩))).2)
    (fun c => by convert hAnchorCap c using 3 <;> (ext a; simp only [Finset.mem_filter])) k H hK hk0 hHk hMass
  have hBad : bad.card≤1 := by
    have h := hPassBudget.2
    convert h using 2
    ext g
    simp only [bad,Finset.mem_filter]
    have hE : pass g=(A g).filter (fun a => ∀ c,if c=anchor a then
      ¬part c a=part c e else a∉actualRankClosure (r c) (insert e S)) := by
      ext a
      simp only [pass,sparseRainbowPass,Finset.mem_filter]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩
    · convert h.2 using 2 <;> (ext a; simp only [pass,sparseRainbowPass,Finset.mem_filter])
    · convert h.2 using 2 <;> (ext a; simp only [pass,sparseRainbowPass,Finset.mem_filter])
  have hPres : commonRankIndependent r (P∪insert e (∅ : Finset E)) :=
    (sparse_contract_independent_union r hr P {e} hPind (fun c => (heP c).trans (Finset.card_singleton e).symm)).2
  have hPair (J : Finset E) (hJG : J⊆G) (U : Finset E) (hU : U.card≤1)
      (hIn : commonRankIndependent r (P∪insert e U))
      (hGood : ∀ g∈J,k/4≤rankLoad w (pass g))
      (hCut : ∀ g∈J,rankLoad w (pass g∩U.biUnion N)≤5*H+1) :
      ∃ T : Finset E,T⊆J.biUnion A ∧ Disjoint T (P∪insert e U) ∧
        commonRankIndependent r (T∪(P∪insert e U)) ∧ ∀ g∈J,(T∩A g).card=1 :=
    sparse_rainbow_insert_passed_families r hr part loc hR h0 hm hs hc S P J hS hP
      (hJG.trans hG) A (fun g hg j hj hn => hDis (hJG hg) (hJG hj) hn) anchor
      (fun g hg a ha => let h := hFam g (hJG hg) a ha; ⟨h.1,h.2.2⟩)
      w hW hFeas k H hk hH hHk hExc (fun g hg => hDegree g (hJG hg))
      e U hU hIn hGood hCut
  have hGain (J : Finset E) (hJG : J⊆G) (U : Finset E) (hU : U.card≤1)
      (heU : e∉U) (hUP : Disjoint U P)
      (hIn : commonRankIndependent r (P∪insert e U))
      (hGood : ∀ g∈J,k/4≤rankLoad w (pass g))
      (hCut : ∀ g∈J,rankLoad w (pass g∩U.biUnion N)≤5*H+1) :
      q e+rankLoad q U+rankLoad q J≤rankLoad q G := by
    obtain ⟨T,hT,hTD,hTI,hCount⟩ := hPair J hJG U hU hIn hGood hCut
    have hDis' : Set.PairwiseDisjoint (↑J : Set E) A := fun g hg j hj hn => hDis (hJG hg) (hJG hj) hn
    have hScore := private_price_of_exact_representatives J A hDis' q q
      (fun g hg a ha => (hFam g (hJG hg) a ha).2.1) T hT hCount
    have hEP : e∉P := fun h => heS (hP h)
    have hPI : Disjoint P (insert e U) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hEP ha
      · exact Finset.disjoint_left.mp hUP hb ha
    have hG' := hOpt _ hTI
    unfold rankLoad at hG' hScore ⊢
    rw [Finset.sum_union hTD,Finset.sum_union hPI,Finset.sum_insert heU,hScore,← hRest,Finset.sum_union hPG] at hG'
    linarith only [hG']
  have hNE : bad.Nonempty := by
    apply Classical.byContradiction
    intro hn
    have h := hGain G Finset.Subset.rfl ∅ (by simp) (by simp) (by simp) hPres
      (fun g hg => le_of_not_gt (fun hh => hn ⟨g,Finset.mem_filter.mpr ⟨hg,hh⟩⟩))
      (fun g hg => by simp [rankLoad]; positivity)
    simp [rankLoad] at h
    have := hq e
    linarith
  obtain ⟨f,hf⟩ := hNE
  have hfG := (Finset.mem_filter.mp hf).1
  let J := G.erase f
  have hJ : J⊆G := Finset.erase_subset _ _
  have hGood (g : E) (hg : g∈J) : k/4≤rankLoad w (pass g) := by
    apply le_of_not_gt
    intro h
    have hg' : g∈bad := Finset.mem_filter.mpr ⟨hJ hg,h⟩
    exact Finset.ne_of_mem_erase hg (Finset.card_le_one.mp hBad _ hg' _ hf)
  have hQ (g : E) (hg : g∈J) : rankLoad w (pass g∩(∅:Finset E).biUnion N)≤5*H+1 := by
    simp [rankLoad]; positivity
  have hJPrice : rankLoad q J+q f=rankLoad q G := by
    unfold rankLoad J
    rw [add_comm,← Finset.sum_insert (Finset.not_mem_erase _ _),Finset.insert_erase hfG]
  have hOne := hGain J hJ ∅ (by simp) (by simp) (by simp) hPres hGood hQ
  have hOne' : q e≤q f := by simp [rankLoad] at hOne hJPrice; linarith only [hOne,hJPrice]
  have hTwo (a : E) (ha : a=f ∨ a∈A f) :
      ∃ c,finiteContractRank (r c) P {e,a}≤1 := by
    by_cases h' : e=a
    · let c := Classical.choice (inferInstance : Nonempty C)
      exact ⟨c,by simpa [h'] using (heP c).le⟩
    apply Classical.byContradiction
    intro hn
    have hInd : ∀ c,finiteContractRank (r c) P {e,a}=({e,a}:Finset E).card := by
      intro c
      have hu := hr.submod c ({e,a}:Finset E) P
      have hc' := hr.cardLe c ({e,a}:Finset E)
      have hn' : ¬finiteContractRank (r c) P {e,a}≤1 := fun h => hn ⟨c,h⟩
      have hC : ({e,a}:Finset E).card=2 := by simp [h']
      unfold finiteContractRank at hn' ⊢
      rw [hC]
      omega
    obtain ⟨hDis',hI⟩ := sparse_contract_independent_union r hr P {e,a} hPind hInd
    have hCut (g : E) (hg : g∈J) :
        rankLoad w (pass g∩({a}:Finset E).biUnion N)≤5*H+1 := by
      rw [Finset.singleton_biUnion]
      by_cases hf' : a=f
      · subst a
        have hE : pass g∩N f=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro t ht
          have ht' := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1
          have hh := hFam g (hJ hg) t ht'
          rcases (sparse_mem_ordinary_neighbors part ord t f).mp (Finset.mem_inter.mp ht).2 with he|⟨c,he,ho⟩
          · exact hh.1 (he.symm ▸ hSubS hfG)
          · have hT := (sparse_mem_ordinary_fiber part ord c t f).mpr ⟨ho,he⟩
            have hB := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd S c f (hSubS hfG) t hT
            have he' : c=anchor t := by
              apply Classical.byContradiction
              intro hn
              exact hh.2.2.2.2 c hn (Finset.mem_filter.mp hB).2
            subst c
            exact Finset.ne_of_mem_erase hg (sparse_ordinary_rows_unique_per_color r hr part loc
              hR h0 ord hOrd S hS (anchor t) f g (hSubS hfG) (hSubS (hJ hg)) t hT
              ((sparse_mem_ordinary_fiber part ord _ _ _).mpr ⟨hh.2.2.1,hh.2.2.2.1⟩)).symm
        simp [hE,rankLoad]; positivity
      · have ha' := ha.resolve_left hf'
        have hSub : pass g∩N a⊆N a\A f := by
          intro t ht
          have hh := Finset.mem_inter.mp ht
          exact Finset.mem_sdiff.mpr ⟨hh.2,fun hf' =>
            Finset.disjoint_left.mp (hDis (hJ hg) hfG (Finset.ne_of_mem_erase hg))
              (Finset.mem_filter.mp hh.1).1 hf'⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hw e).1)).trans (hDegree f hfG a ha')
    have h := hGain J hJ {a} (by simp) (by simpa using h') (by
      exact Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hDis'.symm)
      hI hGood hCut
    have hqa : q a=q f := ha.elim (congrArg q) (fun h => (hFam f hfG a h).2.1)
    have h' := hq e
    have hSingle : rankLoad q {a}=q a := by simp [rankLoad]
    rw [hSingle,hqa] at h
    linarith only [h,hJPrice,h']
  exact ⟨f,hfG,hOne',hTwo f (Or.inl rfl),fun a ha => hTwo a (Or.inr ha)⟩

#print axioms sparse_rainbow_actual_assignment
end
end MatroidBounds
