import Suite.MatroidV10PrivateSlotAtlas
import Suite.MatroidV10PrivateOneDeletion
import Suite.MatroidV10PrivatePlaneGroupLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C G : Type} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
  [Fintype G] [DecidableEq G]

/-- Private slots §6 near-plane corollary. Duplicate lines are permitted.
    No assumption is made on prices or on the choice of optimal sets. -/
theorem original_private_near_planes_exact_marginal
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (group : E → G) (x : E → ℝ) (hx : x∈commonRankSet r)
    (hk : 4≤Fintype.card C)
    (hNear : ∀ g, ((Fintype.card C:ℝ)-1)-
      rankLoad x (Finset.univ.filter (fun e => group e=g)) < 1/(2*(Fintype.card C:ℝ)))
    (hInter : ∀ e f, group e=group f → ∃ c, r c {e,f}≤1) :
    ∃ R : ℝ, 2≤R ∧ R≤(Fintype.card C:ℝ)-1 ∧
      (∀ g, rankLoad x (Finset.univ.filter (fun e => group e=g))≤R) ∧
      (fun e => x e/R)∈Critical.LawHull (commonRankIndependent r) := by
  classical
  have hkR : (4:ℝ)≤Fintype.card C := by exact_mod_cast hk
  by_cases hn : Nonempty E
  swap
  · refine ⟨2,le_rfl,by linarith,?_,?_⟩
    · intro g
      have hS : (Finset.univ : Finset E)=∅ := by
        ext e
        exact False.elim (hn ⟨e⟩)
      simp [hS,rankLoad]
    · have hEq : (fun e => x e/(2:ℝ))=Critical.indicatorReal (∅ : Finset E) := by
        funext e
        exact False.elim (hn ⟨e⟩)
      rw [hEq]
      exact Critical.real_indicator_mem_hull _ _ (fun c => by simp [hr.zero c])
  letI := hn
  let V := Σ i : C, OriginalParallelSlot r hr i
  letI (i : C) : Fintype (OriginalParallelSlot r hr i) := Fintype.ofFinite _
  let label (i : C) (e : E) : V := ⟨i,originalParallelSlot r hr i e⟩
  let ed (e : E) : Finset V := Finset.univ.image (fun i : C => label i e)
  let p (v : V) := rankLoad x (Finset.univ.filter (fun e => v∈ed e))
  let partialMass (g : G) (v : V) :=
    rankLoad x (Finset.univ.filter (fun e => group e=g ∧ v∈ed e))
  obtain ⟨rank,hRank0,hRankCard,hRankMono,hRankSub,hFeas,hProject⟩ :=
    original_parallel_atlas_rank r hr x hx
  have hP (v : V) : p v≤1 := by
    have hh := hFeas {v}
    have h1 : (rank {v}:ℝ)≤1 := by exact_mod_cast (show rank {v}≤1 by simpa using hRankCard {v})
    exact (by simpa [rankLoad,p,ed,label] using hh : p v≤rank {v}).trans h1
  have hM (v : V) (e : E) : v∈ed e ↔ v=label v.1 e := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have h := congrArg Sigma.fst hi
      exact hi.symm.trans (congrArg (fun j => label j e) h)
    · intro h
      exact Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,h.symm⟩
  have hEq (i : C) (a e : E) : label i e∈ed a ↔ r i {a,e}≤1 := by
    rw [hM]
    constructor
    · intro h
      exact (original_parallel_slot_eq_iff r hr i a e).mp (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)
    · intro h
      exact congrArg (Sigma.mk i) ((original_parallel_slot_eq_iff r hr i a e).mpr h).symm
  let d := Fintype.card C-1
  have hd : 2≤d := by dsimp [d]; omega
  have hdR : (d:ℝ)=(Fintype.card C:ℝ)-1 := by
    unfold d
    rw [Nat.cast_sub (show 1≤Fintype.card C by omega),Nat.cast_one]
  have hC : Fintype.card C=d+1 := by dsimp [d]; omega
  let A (g : G) := Finset.univ.filter (fun e => group e=g)
  let U (g : G) := (A g).biUnion ed
  let W (g : G) := rankLoad x (A g)
  let δ := 1/(2*(Fintype.card C:ℝ))
  have hδ : δ≤1/2 := by
    have hh : 1/(2*(Fintype.card C:ℝ))≤1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hh
  have hPart (g : G) (v : V) : partialMass g v≤p v :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.2⟩) (fun e _ _ => hx.1 e)
  have hCard (e : E) : (ed e).card=d+1 := by
    unfold ed
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Sigma.fst h),Finset.card_univ,hC]
  have hColor (e : E) (i : C) : ∃! v∈ed e, (v : V).1=i := by
    refine ⟨label i e,⟨(hM _ _).mpr rfl,rfl⟩,?_⟩
    intro v hv
    exact ((hM _ _).mp hv.1).trans (congrArg (fun c => label c e) hv.2)
  have hNear' (g : G) : (d:ℝ)-W g<δ := by
    rw [hdR]
    exact hNear g
  have hLocal (g : G) :
      W g≤d ∧ (∀ v∈U g,1-((d:ℝ)-W g)≤partialMass g v) ∧
        (∑ v ∈ U g,(1-partialMass g v))=((d:ℝ)+1)*((d:ℝ)-W g) := by
    have hI (e : E) (he : e∈A g) (f : E) (hf : f∈A g) : ∃ v∈ed e,v∈ed f := by
      obtain ⟨i,hi⟩ := hInter e f ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
      exact ⟨label i f,(hEq i e f).mpr hi,(hM _ _).mpr rfl⟩
    have hPartial (v : V) : partialMass g v=rankLoad x ((A g).filter (fun e => v∈ed e)) := by
      unfold partialMass A
      rw [Finset.filter_filter]
    have hNear'' : (d:ℝ)-rankLoad x (A g)<1/(2*((d:ℝ)+1)) := by
      rw [show (d:ℝ)+1=(Fintype.card C:ℝ) by rw [hdR,sub_add_cancel]]
      exact hNear' g
    exact private_near_plane_group_loads ed Sigma.fst (A g) d hd hC
      (fun e _ => hCard e) (fun e _ => hColor e) hI x hx.1 (partialMass g) hPartial
      (fun v => (hPart g v).trans (hP v)) hNear''
  have hHeavy (e : E) (v : V) (he : v∈ed e) : (1/2:ℝ)<partialMass (group e) v := by
    have hv : v∈U (group e) :=
      Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,he⟩
    have hh := (hLocal (group e)).2.1 v hv
    linarith only [hh,hNear' (group e),hδ]
  have hPrivate (v : V) (e f : E) (he : v∈ed e) (hf : v∈ed f) : group e=group f := by
    by_cases hg : group e=group f
    · exact hg
    · exfalso
      let A := Finset.univ.filter (fun a => group a=group e ∧ v∈ed a)
      let B := Finset.univ.filter (fun a => group a=group f ∧ v∈ed a)
      have hd : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro a hA hB
        exact hg ((Finset.mem_filter.mp hA).2.1.symm.trans (Finset.mem_filter.mp hB).2.1)
      have hsub : A∪B⊆Finset.univ.filter (fun a => v∈ed a) := by
        intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rcases Finset.mem_union.mp ha with h|h
        · exact (Finset.mem_filter.mp h).2.2
        · exact (Finset.mem_filter.mp h).2.2
      have hs : rankLoad x A+rankLoad x B≤p v := by
        unfold p
        change _ ≤ rankLoad x (Finset.univ.filter (fun a => v∈ed a))
        have hh : rankLoad x (A∪B)=rankLoad x A+rankLoad x B := Finset.sum_union hd
        rw [← hh]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hx.1 a)
      change partialMass (group e) v+partialMass (group f) v≤p v at hs
      linarith only [hs,hP v,hHeavy e v he,hHeavy f v hf]
  have hOcc (v : V) : ∃ e, v∈ed e := by
    obtain ⟨e,he⟩ := original_parallel_slot_surjective r hr v.1 v.2
    exact ⟨e,(hM v e).mpr (by
      obtain ⟨i,a⟩ := v
      exact congrArg (Sigma.mk i) he.symm)⟩
  let owner (v : V) := group (hOcc v).choose
  have hOwn (e : E) (v : V) (h : v∈ed e) : owner v=group e :=
    hPrivate v (hOcc v).choose e (hOcc v).choose_spec h
  have hGlobal (e : E) (v : V) (he : v∈ed e) : p v=partialMass (group e) v := by
    unfold p partialMass
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨hPrivate v a e h he,h⟩,fun h => h.2⟩
  let levels := insert (0:ℝ) (Finset.univ.image W)
  let R := levels.max' ⟨0,Finset.mem_insert_self _ _⟩
  have hRMax (g : G) : W g≤R :=
    Finset.le_max' levels _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩))
  have hRUp : R≤(d:ℝ) := by
    have hm : R∈levels := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hz|h
    · rw [hz]; positivity
    · obtain ⟨g,_,he⟩ := Finset.mem_image.mp h
      rw [← he]; exact (hLocal g).1
  have hR : 2≤R := by
    let e := Classical.choice hn
    have h := hRMax (group e)
    have hh := hNear' (group e)
    linarith only [h,hh,hδ,hdR,hkR]
  have hSlack' (g : G) : (∑ v ∈ Finset.univ.filter (fun v => owner v=g),(1-p v))≤1/2 := by
    have hEqU : Finset.univ.filter (fun v => owner v=g)=U g := by
      ext v
      constructor
      · intro hv
        have hh : group (hOcc v).choose=g := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨(hOcc v).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
          (hOcc v).choose_spec⟩
      · intro hv
        obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hOwn e v hve).trans (Finset.mem_filter.mp he).2⟩
    rw [hEqU]
    have hMass : (∑ v ∈ U g,(1-p v))=∑ v ∈ U g,(1-partialMass g v) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
      rw [hGlobal e v hve,(Finset.mem_filter.mp he).2]
    rw [hMass,(hLocal g).2.2]
    apply le_of_lt
    have hh := mul_lt_mul_of_pos_left (hNear' g) (show 0<(d:ℝ)+1 by positivity)
    have hUp : ((d:ℝ)+1)*δ=1/2 := by
      rw [hdR,sub_add_cancel]
      unfold δ
      field_simp [show (Fintype.card C:ℝ)≠0 by linarith] <;> ring
    exact hh.trans_eq hUp
  obtain ⟨μ,hμ,hMarg⟩ := private_slot_one_deletion_marginal_transfer rank hRank0 hRankCard hRankMono hRankSub
    group owner ed hOwn x hx.1 R hR hRMax p (fun _ => rfl) hFeas hSlack'
  refine ⟨R,hR,by rwa [← hdR],hRMax,?_⟩
  refine ⟨μ,⟨hμ.1,hμ.2.1,?_⟩,hMarg⟩
  intro S hS
  have hValid := hμ.2.2 S hS
  apply hProject S _ hValid.1
  intro i a ha b hb hEq
  change label i a=label i b at hEq
  have hGa := hOwn a (label i a) ((hM (label i a) a).mpr rfl)
  have hGb := hOwn b (label i a) (by rw [hEq]; exact (hM (label i b) b).mpr rfl)
  have hSame : group a=group b := hGa.symm.trans hGb
  let F := S.filter (fun e => group e=group a)
  have haF : a∈F := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have hbF : b∈F := Finset.mem_filter.mpr ⟨hb,hSame.symm⟩
  by_cases hab : a=b
  · exact hab
  · have hh : ({a,b} : Finset E)⊆F := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact haF
      · rw [Finset.mem_singleton] at he
        rwa [he]
    have hCard := Finset.card_le_card hh
    have hTwo : ({a,b} : Finset E).card=2 := by simp [hab]
    rw [hTwo] at hCard
    exact False.elim (by have h : F.card≤1 := hValid.2 (group a); omega)

#print axioms original_private_near_planes_exact_marginal
end
end MatroidBounds
