import Suite.MatroidV22RainbowActualAssignment
import Suite.MatroidV22RainbowAnchorChoice
import Suite.MatroidV22RainbowAnchorOwnership
import Suite.MatroidV22RainbowClosureBudget
import Suite.MatroidV22RainbowGroupTransfer

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Deterministic full rainbow realization: form true large families,
assign every outside label, choose an actual minimum-deficiency
anchor, and sum the true reciprocal group bounds. -/
theorem sparse_rainbow_actual_sample
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x q : E→ℝ) (hx : x∈commonRankSet r) (hq : ∀ e,0<q e)
    (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S)
    (d : ℕ) (hd : 1000≤d+1) (hK : Fintype.card C=d+1)
    (hExc : ∀ a,((Finset.univ.filter (fun p : C×B => part p.1 a=p.2 ∧
      ¬sparseActualOrdinary part loc p)).card:ℝ)≤((d:ℝ)+1)/100) :
    let k := (d:ℝ)+1
    let H := k/100
    let ord := sparseActualOrdinary part loc
    ∃ (A : E→Finset E) (anchor : E→C) (w : E→ℝ),
      (∀ f∈S,∀ c,(A f).filter (fun a => anchor a=c)=sparseRainbowAnchorRow r part ord S q f c) ∧
      (∀ f∈S,∀ a∈A f,ord (anchor a,part (anchor a) f)) ∧
      (∀ e,0≤w e ∧ w e≤x e) ∧
      rankLoad x Finset.univ-rankLoad w Finset.univ≤sparseRainbowClosureSlack r S x ∧
      let P := S.filter (fun f => rankLoad w (A f)<k-4*H)
      let D := sparseRainbowAnchorDeficit r part ord S x w q
      rankLoad x Finset.univ≤k*P.card-(d:ℝ)*rankLoad x P+
        (d:ℝ)*((S\P).card:ℝ)+(d:ℝ)/((d:ℝ)-1)*rankLoad (fun e => x e-1/(d:ℝ)) (S\P)+
        (d:ℝ)/((d:ℝ)-1)*((D+sparseRainbowClosureSlack r P x)/(k-4*H)) := by
  classical
  dsimp only
  let k : ℝ := (d:ℝ)+1
  let H := k/100
  let ord := sparseActualOrdinary part loc
  have hk : (1000:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hH : 0≤H := by dsimp [H]; positivity
  have hDen : 0<k-4*H := by
    have hh : k-4*H=(24/25:ℝ)*k := by dsimp [H]; ring
    rw [hh]
    exact mul_pos (by norm_num) (by linarith only [hk])
  have hd' : 1<d := by omega
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  obtain ⟨A,anchor,w,hRow,hDis,hFam,hw,hFeas,hWLoss⟩ :=
    sparse_rainbow_actual_anchor_families r hr part loc hR h0 hm S hS x q hx
  let P := S.filter (fun f => rankLoad w (A f)<k-4*H)
  let G := S\P
  let U := sparseLiteralClosure r P
  let Out := (Finset.univ : Finset E)\(S∪U)
  let D := sparseRainbowAnchorDeficit r part ord S x w q
  have hP : P⊆S := Finset.filter_subset _ _
  have hG : G⊆S := Finset.sdiff_subset
  have hPG : P∪G=S := by
    ext e
    simp only [P,G,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have hMass (g : E) (hg : g∈G) : k-4*H≤rankLoad w (A g) :=
    le_of_not_gt (fun h => (Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨hG hg,h⟩))
  have hD' (a : E) : (((Finset.univ : Finset C).filter (fun c => ¬ord (c,part c a))).card:ℝ)≤H := by
    let W := (Finset.univ : Finset C).filter (fun c => ¬ord (c,part c a))
    let φ (c : C) := (c,part c a)
    have hSub : W.image φ⊆(Finset.univ : Finset (C×B)).filter (fun p => part p.1 a=p.2 ∧ ¬ord p) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hc).2⟩
    have h := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ (fun c j h => congrArg Prod.fst h)] at h
    exact (by exact_mod_cast h : (W.card:ℝ)≤_).trans (hExc a)
  have hDeg (g : E) (hg : g∈G) (a : E) (ha : a∈A g) := sparse_rainbow_actual_cross_degree
    r hr part loc hR h0 hm S hS x w q hx hw hq hOpt g (hG hg) (A g) anchor
    (fun b hb => let h := hFam g (hG hg) b hb; ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)
    hFeas k H hK' (hMass g hg) a ha (hD' a)
  have hOut (e : E) (he : e∈Out) (c : C) : finiteContractRank (r c) P {e}=1 := by
    have ht : e∉actualRankClosure (r c) P := fun h =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,h⟩))
    have hNe : r c (insert e P)≠r c P := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hLo := hr.mono c (Finset.subset_insert e P)
    have hh := hr.step c P e
    unfold finiteContractRank
    rw [show ({e}:Finset E)∪P=insert e P by ext a; simp [or_comm]]
    omega
  have hAssign (e : E) (he : e∈Out) := sparse_rainbow_actual_assignment
    r hr part loc hR h0 hm hs hc S P G hS hP Finset.Subset.rfl A
    (fun a ha b hb hn => hDis (hG ha) (hG hb) hn) anchor x q w hx hw hq hOpt
    (fun g hg a ha => let h := hFam g (hG hg) a ha; ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)
    hFeas k H hk hK' hH le_rfl hExc hMass hDeg hPG
    e (fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)) (hOut e he)
  choose target htarget hqtarget hmeetf hmeet using hAssign
  let assign (e : E) : E := if he : e∈Out then target e he else e
  let Q (g : E) := Out.filter (fun e => assign e=g)
  have hQ (e : E) (he : e∈Out) : assign e∈G := by simpa only [assign,dif_pos he] using htarget e he
  have hPart : Out=G.biUnion Q := by
    ext e
    constructor
    · intro he; exact Finset.mem_biUnion.mpr ⟨assign e,hQ e he,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
    · intro he
      obtain ⟨g,hg,h⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp h).1
  have hDisQ : Set.PairwiseDisjoint (↑G : Set E) Q := fun g hg j hj hn =>
    Finset.disjoint_left.mpr (fun e he he' =>
      hn ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2))
  have hPair (e : E) (he : e∈Out) :
      ∃ c,finiteContractRank (r c) P {e,assign e}≤1 := by
    simpa only [assign,dif_pos he] using hmeetf e he
  let pick (e : E) : C := if he : e∈Out then (hPair e he).choose else Classical.choice inferInstance
  have hPick (e : E) (he : e∈Out) :
      e∈actualRankClosure (r (pick e)) S ∧ finiteContractRank (r (pick e)) P {e,assign e}≤1 := by
    have hc : finiteContractRank (r (pick e)) P {e,assign e}≤1 := by
      simpa only [pick,dif_pos he] using (hPair e he).choose_spec
    have hF (c : C) : finiteContractRank (r c) P {assign e}=1 := by
      have hInd := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S
        (insert (assign e) P) (Finset.insert_subset (hG (hQ e he)) hP) (hS c)
      have hI := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hP (hS c)
      unfold finiteContractRank
      rw [show ({assign e}:Finset E)∪P=insert (assign e) P by ext a; simp [or_comm],
        hInd,hI,Finset.card_insert_of_not_mem (Finset.mem_sdiff.mp (hQ e he)).2]
      omega
    refine ⟨?_,hc⟩
    apply Classical.byContradiction
    intro hn
    exact sparse_rainbow_blocked_free_distinct_residual (r (pick e)) (hr.mono _) (hr.submod _) P S hP
      e (assign e) (subset_actualRankClosure _ _ (hG (hQ e he))) hn (hF _) hc
  have hOwn (g : E) (hg : g∈G) (a : E) (ha : a∈A g) : a∈Q g := by
    have h := hFam g (hG hg) a ha
    have hRel := sparse_rainbow_anchor_original_release_and_owner r hr part loc hR h0 hm S P hS hP
      g a hg (anchor a) h.2.2.1 h.2.2.2.1 h.2.2.2.2.2
    have hu : a∉U := by
      intro hu
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hu
      have ht := (Finset.mem_filter.mp hc).2
      have hh := hRel.1 c
      unfold finiteContractRank at hh
      rw [show ({a}:Finset E)∪P=insert a P by ext e; simp [or_comm],ht,Nat.sub_self] at hh
      contradiction
    have he : a∈Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh =>
      (Finset.mem_union.mp hh).elim h.1 hu⟩
    obtain ⟨c,hc⟩ := hPair a he
    exact Finset.mem_filter.mpr ⟨he,hRel.2 (assign a) (hQ a he) c hc⟩
  obtain ⟨z,hz,_,hZ,hZLoss⟩ := sparse_residual_simultaneous_clip
    (Finset.univ : Finset C) r (fun c => actualRankClosure (r c) P)
    (fun c _ _ h => hr.mono c h) (hr.submod) x hx.1 hx.2
  have hZF (c : C) (T : Finset E) (hT : ∀ e∈T,finiteContractRank (r c) P {e}=1) :
      rankLoad z T≤finiteContractRank (r c) P T := by
    let C' := actualRankClosure (r c) P
    have hD : Disjoint T C' := Finset.disjoint_left.mpr (fun e he hc => by
      have ht := (Finset.mem_filter.mp hc).2
      have h := hT e he
      unfold finiteContractRank at h
      rw [show ({e}:Finset E)∪P=insert e P by ext a; simp [or_comm],ht,Nat.sub_self] at h
      contradiction)
    have h := hZ c (Finset.mem_univ _) T hD
    have hrC : r c C'=r c P := actualRankClosure_rank (r c) (hr.mono c) (hr.submod c) _
    have hE := rank_union_closure_eq (r c) (hr.mono c) (hr.submod c) P C' T
      (subset_actualRankClosure (r c) P) hrC
    unfold finiteContractRank at h ⊢
    rw [Finset.union_comm T C',hE,Finset.union_comm P T,hrC] at h
    exact h
  have hLoss : rankLoad (fun e => x e-z e) Finset.univ≤sparseRainbowClosureSlack r P x := by
    rw [show rankLoad (fun e => x e-z e) Finset.univ=
      rankLoad x Finset.univ-rankLoad z Finset.univ from Finset.sum_sub_distrib]
    apply hZLoss.trans_eq
    unfold sparseRainbowClosureSlack
    apply Finset.sum_congr rfl
    intro c _
    rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c)]
    congr 1
    exact_mod_cast (independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hP (hS c))
  have hAnchorCap (f : E) (hf : f∈S) (c : C) (ho : ord (c,part c f)) :
      x f+rankLoad x ((A f).filter (fun e => anchor e=c))≤1 := by
    let T := (A f).filter (fun e => anchor e=c)
    have hE : T=sparseRainbowAnchorRow r part ord S q f c := hRow f hf c
    have hn : f∉T := by
      intro hh; rw [hE] at hh
      exact (Finset.mem_filter.mp hh).2.1 hf
    have hSub : insert f T⊆sparseOrdinaryFiber part ord c f := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (sparse_mem_ordinary_fiber part ord _ _ _).mpr ⟨ho,rfl⟩
      · rw [hE] at ha; exact (Finset.mem_filter.mp ha).1
    have h := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx.1 e)).trans
      (sparse_ordinary_fiber_unit r part loc hR h0 ord hOrd x hx.2 c f)
    change (∑ e∈insert f T,x e)≤1 at h
    rw [Finset.sum_insert hn] at h
    exact h
  obtain ⟨j,hj,hMin⟩ := sparse_rainbow_choose_minimum_actual_anchors S G hG A
    (fun f hf g hg h => hDis (hG hf) (hG hg) h) anchor (fun f c => ord (c,part c f))
    x w z hw hz H k (sparseRainbowClosureSlack r P x) hMass hDen
    (fun f hf a ha => (hFam f hf a ha).2.2.1) hAnchorCap hLoss
  let F (g : E) := (A g).filter (fun e => anchor e=j g)
  have hDsum : (∑ f∈S,∑ c∈Finset.univ.filter (fun c => ord (c,part c f)),
      (1-x f-rankLoad w ((A f).filter (fun e => anchor e=c))))=D := by
    unfold D sparseRainbowAnchorDeficit sparseOrdinaryRows
    simp only [Finset.sum_filter]
    let pay (i : E×C) : ℝ := if ord (i.2,part i.2 i.1) then
      1-x i.1-rankLoad w (sparseRainbowAnchorRow r part ord S q i.1 i.2) else 0
    have hPay := Finset.sum_product S (Finset.univ : Finset C) pay
    refine Eq.trans ?_ hPay.symm
    apply Finset.sum_congr rfl
    intro f hf
    apply Finset.sum_congr rfl
    intro c _
    unfold pay
    rw [hRow f hf c]
  rw [hDsum] at hMin
  have hgRank (g : E) (hg : g∈G) (c : C) : finiteContractRank (r c) P {g}=1 := by
    have hInd := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S
      (insert g P) (Finset.insert_subset (hG hg) hP) (hS c)
    have hI := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) S P hP (hS c)
    unfold finiteContractRank
    rw [show ({g}:Finset E)∪P=insert g P by ext a; simp [or_comm],hInd,hI,
      Finset.card_insert_of_not_mem (Finset.mem_sdiff.mp hg).2]
    omega
  let α := (d:ℝ)/((d:ℝ)-1)
  have hα : 0≤α := by
    have hh : (1:ℝ)<d := by exact_mod_cast hd'
    exact div_nonneg (by positivity) (by linarith)
  have hOne (g : E) (hg : g∈G) :
      x g+rankLoad z (Q g)≤(d:ℝ)+α*(x g-1/(d:ℝ))+α*(1-x g-rankLoad z (F g)) := by
    apply sparse_rainbow_actual_group_transfer r hr part loc hR hm h0 P S hP g (j g)
      (hOrd _ _ (hj g hg).1) (hgRank g hg) (Q g) (F g)
      (fun a ha => hOwn g hg a (Finset.mem_filter.mp ha).1)
      (fun hh => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).2 (Finset.mem_union_left _ (hG hg)))
      (fun a ha => let h := Finset.mem_filter.mp ha; h.2 ▸ (hFam g (hG hg) a h.1).2.2.2.1)
      (fun a ha c hne => let h := Finset.mem_filter.mp ha;
        (hFam g (hG hg) a h.1).2.2.2.2.2 c (h.2.symm ▸ hne))
      z x hz (hj g hg).2 hx.2 hZF
      (fun e he c => hOut e (Finset.mem_filter.mp he).1 c) pick
      (fun e he => let h := Finset.mem_filter.mp he; h.2 ▸ hPick e h.1)
      _ d hd' hK
    intro a ha b hb
    obtain ⟨hOutB,hEqB⟩ := Finset.mem_filter.mp hb
    have hb' : target b hOutB=g := by simpa only [assign,dif_pos hOutB] using hEqB
    obtain ⟨c,hc⟩ := hmeet b hOutB a (hb'.symm ▸ (Finset.mem_filter.mp ha).1)
    exact ⟨c,by simpa only [Finset.pair_comm] using hc⟩
  have hUnionX : rankLoad x Finset.univ≤rankLoad x U+rankLoad x G+rankLoad x Out := by
    have hSub : (Finset.univ : Finset E)⊆U∪G∪Out := by
      intro a _
      by_cases h : a∈S∪U
      · rcases Finset.mem_union.mp h with hs'|hu
        · rw [← hPG] at hs'
          rcases Finset.mem_union.mp hs' with hp|hg
          · let c₀ : C := Classical.choice inferInstance
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨c₀,Finset.mem_univ _,subset_actualRankClosure (r c₀) P hp⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => hx.1 a)
    exact hh.trans ((rank_load_union_le x hx.1 (U∪G) Out).trans
      (add_le_add_right (rank_load_union_le x hx.1 U G) _))
  have hClip : rankLoad x Out-rankLoad z Out≤sparseRainbowClosureSlack r P x := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Out)
      (fun a _ _ => sub_nonneg.mpr (hz a).2)
    unfold rankLoad
    rw [← Finset.sum_sub_distrib]
    exact hh.trans hLoss
  have hU := sparse_rainbow_actual_closure_union_charge r P x hx.1
  rw [hK'] at hU
  dsimp only at hU
  rw [show k-1=(d:ℝ) by dsimp [k]; ring] at hU
  change rankLoad x U≤k*(P.card:ℝ)-(d:ℝ)*rankLoad x P-sparseRainbowClosureSlack r P x at hU
  have hGroup : rankLoad x G+rankLoad z Out≤(d:ℝ)*(G.card:ℝ)+
      α*rankLoad (fun e => x e-1/(d:ℝ)) G+α*((D+sparseRainbowClosureSlack r P x)/(k-4*H)) := by
    have hh := Finset.sum_le_sum hOne
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
    have hQsum : (∑ g∈G,rankLoad z (Q g))=rankLoad z Out := by
      unfold rankLoad
      rw [hPart,Finset.sum_biUnion hDisQ]
    rw [hQsum] at hh
    have h := mul_le_mul_of_nonneg_left hMin hα
    change α*(∑ g∈G,(1-x g-rankLoad z (F g)))≤_ at h
    change rankLoad x G+rankLoad z Out≤(G.card:ℝ)*(d:ℝ)+
      α*rankLoad (fun e => x e-1/(d:ℝ)) G+α*(∑ g∈G,(1-x g-rankLoad z (F g))) at hh
    linarith only [hh,h,mul_comm (d:ℝ) (G.card:ℝ)]
  refine ⟨A,anchor,w,hRow,(fun f hf a ha => (hFam f hf a ha).2.2.1),hw,hWLoss,?_⟩
  change rankLoad x Finset.univ≤k*(P.card:ℝ)-(d:ℝ)*rankLoad x P+
    (d:ℝ)*(G.card:ℝ)+α*rankLoad (fun e => x e-1/(d:ℝ)) G+
    α*((D+sparseRainbowClosureSlack r P x)/(k-4*H))
  calc
    _ ≤ rankLoad x U+rankLoad x G+rankLoad x Out := hUnionX
    _ ≤ (k*(P.card:ℝ)-(d:ℝ)*rankLoad x P-sparseRainbowClosureSlack r P x)+rankLoad x G+
        (rankLoad z Out+sparseRainbowClosureSlack r P x) :=
      add_le_add (add_le_add_right hU _) (show rankLoad x Out≤rankLoad z Out+sparseRainbowClosureSlack r P x by linarith only [hClip])
    _ = (k*(P.card:ℝ)-(d:ℝ)*rankLoad x P)+(rankLoad x G+rankLoad z Out) := by ring
    _ ≤ (k*(P.card:ℝ)-(d:ℝ)*rankLoad x P)+((d:ℝ)*(G.card:ℝ)+
        α*rankLoad (fun e => x e-1/(d:ℝ)) G+α*((D+sparseRainbowClosureSlack r P x)/(k-4*H))) :=
      add_le_add_left hGroup _
    _ = _ := by ring

#print axioms sparse_rainbow_actual_sample
end
end MatroidBounds
