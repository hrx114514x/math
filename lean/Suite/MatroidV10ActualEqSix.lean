import Suite.MatroidV10AtlasLabels
import Suite.MatroidV10GroupCoverage
import Suite.MatroidV10EqSix
import Suite.MatroidV10SlotInterpretation

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

/-- Original Eq. (6) for the actual price-defined retained pivot groups:
    construct and verify the entire shared color atlas and pay precisely
    the closure slack; no arbitrary abstract atlas is supplied. -/
theorem actual_groups_bound_with_closure_slack
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (qx : ∀ e, 0 < q e) (hx : ∀ e, 0 ≤ x e) (hrank : ∀ c F, rankLoad x F ≤ r c F)
    (S I : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (c₀ c₁ : C) (hc : c₀ ≠ c₁) (hk : 1 < Fintype.card C)
    (kept : E → Option E)
    (hKept : ∀ e f, kept e = some f → f ∈ S \ I ∧
      (e=f ∨ (q e=q f ∧ ∃ u : SimpleClient r S f, u.item = e))) :
    (∑ f ∈ S \ I, rankLoad x (groupOfPivot kept f)) ≤
      ((S \ I).card : ℝ) * ((Fintype.card C-1 : ℕ):ℝ) +
      ∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S)) := by
  classical
  obtain ⟨L,hCenter,hOutside,hMeet⟩ := actual_common_group_atlas_labels r hr q qx S hS hopt kept
    (fun e f h => ⟨(Finset.mem_sdiff.mp (hKept e f h).1).1,(hKept e f h).2⟩)
  let V := Σ c : C, RankSlot r hr S c
  letI (c : C) : Fintype (RankSlot r hr S c) := Fintype.ofFinite _
  let ed (e : E) : Finset V := Finset.univ.image (fun c : C => (⟨c,L e c⟩ : V))
  let U := (S \ I).biUnion (groupOfPivot kept)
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
  have hME (p e g : E) (_ : p ∈ S \ I)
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
  have h := contracted_group_bound_with_closure_slack x hx (S \ I) (groupOfPivot kept)
    (groupOfPivot_disjoint kept _) ed Sigma.fst c₀ c₁ hc _ hk
    (fun e _ => hCard e) (fun e _ => hLabel e) (fun f hf e he g hg => hME f e g hf he hg) r S cover
    (fun c => subset_actualRankClosure (r c) S)
    (fun c => actualRankClosure_rank (r c) (hr.mono c) (hr.submod c) S)
    hrank hr.mono hr.submod slot (fun _ => rfl) hOutsideProj
  have hScore (c : C) : r c S = S.card := hS c
  simpa only [hScore,cover] using h

#print axioms actual_groups_bound_with_closure_slack
end
end MatroidBounds
