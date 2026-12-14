import Suite.MatroidV10OneThirdAtlas
import Suite.MatroidV10GroupCoverage
import Suite.MatroidV10RigidityOverload
import Suite.MatroidV10RigiditySlotFiber
import Suite.MatroidV10RigidityProtectedClip
import Suite.MatroidV10SlotInterpretation

namespace MatroidBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

/-- Part II exact retained half-price group bound:
    construct and verify the entire shared color atlas and pay precisely
    the closure slack; no arbitrary abstract atlas is supplied. -/
theorem half_price_actual_clipped_atlas
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (qx : ∀ e, 0 < q e) (hx : ∀ e, 0 ≤ x e) (hrank : ∀ c F, rankLoad x F ≤ r c F)
    (S I : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hRank : ∀ c F, r c F = ∑ j, localRank c j (F.filter (fun e => part c e=j)))
    (hZero : ∀ c j, localRank c j ∅=0)
    (hOne : ∀ c e, r c {e}=1)
    (hSimple : ∀ c e, e∈I → ∀ F : Finset E, (∀ f∈F, part c f=part c e) →
      localRank c (part c e) F≤1)
    (kept : E → Option E)
    (hKept : ∀ e f, kept e = some f → f ∈ S ∩ I ∧
      (e=f ∨ ∃ u : HalfPriceClient r q S f, u.item = e)) :
    ∃ (ed : E → Finset (Σ c : C, RankSlot r hr S c)) (y : E → ℝ),
      (∀ e, (ed e).card = Fintype.card C) ∧
      (∀ e c, ∃! v, v ∈ ed e ∧ v.1=c) ∧
      (∀ f ∈ S∩I, ∀ e∈groupOfPivot kept f, ∀ g∈groupOfPivot kept f,
        ∃ v, v∈ed e ∧ v∈ed g) ∧
      (∀ e ∈ (S∩I).biUnion (groupOfPivot kept), ∀ g ∈ (S∩I).biUnion (groupOfPivot kept),
        ∀ v, v∈ed e → v∈ed g → part v.1 e=part v.1 g) ∧
      (∀ e, 0 ≤ y e ∧ y e≤x e) ∧ (∀ e ∈ I, y e=x e) ∧
      (∀ v, rankLoad y (((S∩I).biUnion (groupOfPivot kept)).filter (fun e => v∈ed e))≤1) ∧
      rankLoad x ((S∩I).biUnion (groupOfPivot kept)) -
        rankLoad y ((S∩I).biUnion (groupOfPivot kept)) ≤
        ∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S)) := by
  classical
  obtain ⟨L,hCenter,hOutside,hMeet⟩ := half_price_actual_common_atlas r hr q (fun e => (qx e).le) S hS hopt kept
    (fun e f h => ⟨(Finset.mem_inter.mp (hKept e f h).1).1,(hKept e f h).2⟩)
  let V := Σ c : C, RankSlot r hr S c
  letI (c : C) : Fintype (RankSlot r hr S c) := Fintype.ofFinite _
  let ed (e : E) : Finset V := Finset.univ.image (fun c : C => (⟨c,L e c⟩ : V))
  let U := (S ∩ I).biUnion (groupOfPivot kept)
  have hMem (e : E) (c : C) (a : RankSlot r hr S c) :
      (⟨c,a⟩ : V) ∈ ed e ↔ L e c = a := by
    constructor
    · intro h
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
      have hdc : d=c := congrArg Sigma.fst hd
      subst d
      exact eq_of_heq (Sigma.mk.inj_iff.mp hd).2
    · intro h
      exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,congrArg (Sigma.mk c) h⟩
  have hCard (e : E) : (ed e).card = Fintype.card C := by
    unfold ed
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Sigma.fst h),Finset.card_univ]
  have hLabel (e : E) (c : C) : ∃! v : V, v ∈ ed e ∧ v.1=c := by
    refine ⟨⟨c,L e c⟩,⟨(hMem e c _).2 rfl,rfl⟩,?_⟩
    rintro ⟨d,a⟩ ⟨hm,hd⟩
    change d=c at hd
    subst d
    exact congrArg (Sigma.mk c) ((hMem e c _).1 hm).symm
  have hME (p e g : E) (_ : p ∈ S ∩ I)
      (he : e ∈ groupOfPivot kept p) (hg : g ∈ groupOfPivot kept p) :
      ∃ v, v ∈ ed e ∧ v ∈ ed g := by
    obtain ⟨c,hc'⟩ := hMeet e g p (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hg).2
    exact ⟨⟨c,L e c⟩,(hMem e c _).2 rfl,(hMem g c _).2 hc'.symm⟩
  let cover (c : C) := actualRankClosure (r c) S
  let slot (v : V) := U.filter (fun e => v ∈ ed e)
  have hOutsideProj (c : C) (v : V) (hc' : v.1=c) (hOver : 1 < rankLoad x (slot v)) :
      Disjoint (cover c) (slot v) ∧
      ∃ a : {e : E // r c (insert e S) = r c S + 1},
        ∀ e ∈ slot v, ∃ he, Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
          (⟨e,he⟩ : {e : E // r c (insert e S) = r c S + 1}) =
          Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c)) a := by
    obtain ⟨d,label⟩ := v
    change d=c at hc'
    subst d
    apply overloaded_slot_is_outside x (r c) (hrank c) (hr.mono c) (hr.submod c) (hr.zero c)
      S (cover c) (slot ⟨c,label⟩) (fun _ h => (Finset.mem_filter.mp h).2) label
    · intro p hp
      refine ⟨hr.singleton c p,?_⟩
      intro e he
      obtain ⟨hU,hv⟩ := Finset.mem_filter.mp he
      obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hU
      exact hCenter e f (Finset.mem_filter.mp hf).2 c p (((hMem e c _).1 hv).trans hp)
    · intro o ho e he
      obtain ⟨hU,hv⟩ := Finset.mem_filter.mp he
      obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hU
      exact hOutside e f (Finset.mem_filter.mp hf).2 c o (((hMem e c _).1 hv).trans ho)
    · exact hOver
  have hOver := actual_atlas_total_overload_bound x (S ∩ I) (groupOfPivot kept) ed Sigma.fst
    (fun e _ => hLabel e) r S cover
    (fun c => subset_actualRankClosure (r c) S)
    (fun c => actualRankClosure_rank (r c) (hr.mono c) (hr.submod c) S)
    hrank hr.mono hr.submod slot (fun _ => rfl) hOutsideProj
  have hScore (c : C) : r c S = S.card := hS c
  have hC (c : C) (label : RankSlot r hr S c) (f : E) (hf : label=Sum.inl f) (g : E)
      (hg : g∈slot ⟨c,label⟩) : r c {g,f}≤1 := by
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hg
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hu
    exact hCenter g p (Finset.mem_filter.mp hp).2 c f (((hMem g c _).1 hv).trans hf)
  have hO (c : C) (label : RankSlot r hr S c)
      (a : Quotient (contractedParallel (r c) S (hr.mono c) (hr.submod c))) (ha : label=Sum.inr a)
      (g : E) (hg : g∈slot ⟨c,label⟩) : ∃ h,
        Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
          (⟨g,h⟩ : {v : E // r c (insert v S)=r c S+1})=a := by
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hg
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hu
    exact hOutside g p (Finset.mem_filter.mp hp).2 c a (((hMem g c _).1 hv).trans ha)
  have hProt (v : V) (_ : v∈Finset.univ) (hv : 1 < rankLoad x (slot v)) : Disjoint I (slot v) := by
    apply Finset.disjoint_left.mpr
    intro e he hes
    obtain ⟨c,l⟩ := v
    exact (not_lt_of_ge (projected_slot_containing_simple_is_not_overloaded
      (part c) (localRank c) (r c) (hRank c) (hr.zero c) (hZero c) (hOne c) (hr.mono c) (hr.submod c)
      x (hrank c) S (slot ⟨c,l⟩) e hes (hSimple c e he) l (hC c l) (hO c l))) hv
  obtain ⟨y,hy,hyx,hyCap,hyKeep,hyLoss⟩ :=
    protected_simultaneous_clipping x hx U I Finset.univ slot (fun v _ => Finset.filter_subset _ _) hProt
  refine ⟨ed,y,hCard,hLabel,(fun f hf e he g hg => hME f e g hf he hg),?_,fun e => ⟨hy e,hyx e⟩,hyKeep,fun v => hyCap v (Finset.mem_univ v),?_⟩
  · rintro e he g hg ⟨c,l⟩ hev hgv
    have hes : e∈slot ⟨c,l⟩ := Finset.mem_filter.mpr ⟨he,hev⟩
    have hgs : g∈slot ⟨c,l⟩ := Finset.mem_filter.mpr ⟨hg,hgv⟩
    cases l with
    | inl f =>
      exact (parallel_respects_original_summand (part c) (localRank c) (r c) (hRank c)
        (hr.zero c) e f (hOne c e) (hOne c f) (hC c _ f rfl e hes)).trans
        (parallel_respects_original_summand (part c) (localRank c) (r c) (hRank c)
          (hr.zero c) g f (hOne c g) (hOne c f) (hC c _ f rfl g hgs)).symm
    | inr a =>
      obtain ⟨her,heq⟩ := hO c _ a rfl e hes
      obtain ⟨hgr,hgq⟩ := hO c _ a rfl g hgs
      exact contracted_slot_respects_original_summand (part c) (localRank c) (r c) (hRank c)
        (hr.mono c) (hr.submod c) S ⟨e,her⟩ ⟨g,hgr⟩ (heq.trans hgq.symm)
  · exact hyLoss.trans (by simpa only [hScore,cover] using hOver)

#print axioms half_price_actual_clipped_atlas
end
end MatroidBounds
