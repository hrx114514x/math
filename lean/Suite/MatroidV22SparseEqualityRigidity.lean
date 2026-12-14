import Suite.MatroidV22SparseEqualityPlaneGeometry

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The forward direction of Exact Sparse Corollary 4 on its prescribed
positive support: full original ranks split by actual parallel slots,
and the disjoint uniformly weighted plane components are explicit. -/
theorem sparse_exact_equality_rigidity
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (x q : E→ℝ) (hx : x∈commonRankSet M.r)
    (hxP : ∀ e,0<x e) (hq : ∀ e,0<q e)
    (hOpt : ∀ S,commonRankIndependent M.r S → rankLoad q S≤1)
    (hValue : Critical.objective q x=d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (slot : C→E→V) (col : V→C) (G : Finset E) (A : E→Finset E),
      let ed (a : E) := (Finset.univ : Finset C).image (fun c => slot c a)
      let L (g : E) := (A g).image ed
      let P (g : E) := (A g).biUnion ed
      (∀ c a,col (slot c a)=c) ∧
      (∀ c T,M.r c T=(T.image (slot c)).card) ∧
      Finset.univ=G.biUnion A ∧ Set.PairwiseDisjoint (↑G : Set E) A ∧
      Set.PairwiseDisjoint (↑G : Set E) P ∧
      (∀ g∈G,∀ e∈A g,q e=q g) ∧
      (∀ g∈G,(L g).card=d*d) ∧
      (∀ g∈G,∀ l∈L g,∀ m∈L g,l≠m → (l∩m).card=1) ∧
      (∀ g∈G,∀ c,((P g).filter (fun v => col v=c)).card=d) ∧
      (∀ g∈G,∀ v∈P g,∀ w∈P g,col v≠col w → ∃! l,l∈L g ∧ v∈l ∧ w∈l) ∧
      (∀ g∈G,∀ l∈L g,rankLoad x ((A g).filter (fun e => ed e=l))=1/(d:ℝ)) := by
  classical
  obtain ⟨G,A,hG,hCover,hDis,hMass,hEq,hMeet⟩ := sparse_literal_equality_groups
    M d hd hK x q hx hxP hq hOpt hValue
  let V := Sigma (OriginalParallelSlot M.r M.hr)
  letI : Fintype V := Fintype.ofFinite V
  letI : DecidableEq V := Classical.decEq V
  let s (c : C) (a : E) := originalParallelSlot M.r M.hr c a
  let slot (c : C) (a : E) : V := ⟨c,s c a⟩
  let col (v : V) := v.1
  let ed (a : E) := (Finset.univ : Finset C).image (fun c => slot c a)
  let L (g : E) := (A g).image ed
  let P (g : E) := (A g).biUnion ed
  have hIn (c : C) (a : E) : slot c a∈ed a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSi (v : V) (a : E) : v∈ed a ↔ slot (col v) a=v := by
    constructor
    · intro hv
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      rfl
    · intro h; rw [← h]; exact hIn _ _
  have hCard (a : E) : (ed a).card=d+1 := by
    unfold ed
    rw [Finset.card_image_of_injective _ (fun c b h => congrArg col h),Finset.card_univ,hK]
  have hUnique (a : E) (c : C) : ∃! v,v∈ed a ∧ col v=c := by
    refine ⟨slot c a,⟨hIn c a,rfl⟩,?_⟩
    intro v hv
    have hh := (hSi v a).mp hv.1
    rw [hv.2] at hh
    exact hh.symm
  have hParallel (c : C) (a b : E) :
      s c a=s c b ↔ M.r c {a,b}≤1 :=
    original_parallel_slot_eq_iff M.r M.hr c a b
  let rep (c : C) (v : OriginalParallelSlot M.r M.hr c) : E :=
    (original_parallel_slot_surjective M.r M.hr c v).choose
  have hRep (c : C) (v : OriginalParallelSlot M.r M.hr c) : s c (rep c v)=v :=
    (original_parallel_slot_surjective M.r M.hr c v).choose_spec
  have hRepInj (c : C) : Function.Injective (rep c) := fun a b he => by
    have hh := congrArg (s c) he
    simpa only [hRep] using hh
  have hCap (v : V) : rankLoad x (Finset.univ.filter (fun e => v∈ed e))≤1 := by
    rcases v with ⟨c,v⟩
    let T := (Finset.univ : Finset E).filter (fun e => (⟨c,v⟩:V)∈ed e)
    have hSlot (a : E) (ha : a∈T) : s c a=v := by
      have hh := (hSi (⟨c,v⟩:V) a).mp (Finset.mem_filter.mp ha).2
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    have hh := rank_of_one_contracted_slot (M.r c) ∅ (M.hr.mono c) (M.hr.submod c)
      (rep c v) (by simp [M.hr.singleton,M.hr.zero]) T (fun e he => by
        have hPar := (hParallel c e (rep c v)).mp ((hSlot e he).trans (hRep c v).symm)
        simpa [M.hr.zero] using hPar)
    apply (hx.2 c T).trans
    have hRank : M.r c T≤1 := by simpa [M.hr.zero] using hh
    exact_mod_cast hRank
  have hPlane (g : E) (hg : g∈G) :=
    sparse_literal_exact_plane_geometry (A g) ed col d (by omega) hK
      (fun a _ => hCard a) (fun a _ => hUnique a)
      (fun a ha b hb => by
        obtain ⟨c,hc⟩ := hMeet g hg a ha b hb
        have hh : slot c a=slot c b := congrArg (Sigma.mk c) ((hParallel c a b).mpr hc)
        exact ⟨slot c a,hIn c a,hh.symm ▸ hIn c b⟩)
      x hx.1 (fun v => (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun e _ _ => hx.1 e)).trans (hCap v)) (hMass g hg)
  have hPDis : Set.PairwiseDisjoint (↑G : Set E) P := by
    intro g hg j hj hn
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hDG : Disjoint ((A g).filter (fun e => v∈ed e)) ((A j).filter (fun e => v∈ed e)) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hDis hg hj hn))
    have hSub : ((A g).filter (fun e => v∈ed e))∪((A j).filter (fun e => v∈ed e))⊆
        Finset.univ.filter (fun e => v∈ed e) :=
      Finset.union_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hG := (hPlane g hg).2.2.2.2.1 v hv
    have hJ := (hPlane j hj).2.2.2.2.1 v hw
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hx.1 e)).trans (hCap v)
    rw [Finset.sum_union hDG] at hh
    change rankLoad x ((A g).filter (fun e => v∈ed e))+
      rankLoad x ((A j).filter (fun e => v∈ed e))≤1 at hh
    linarith only [hh,hG,hJ]
  have hRank (c : C) (T : Finset E) : M.r c T=(T.image (slot c)).card := by
    let U := (Finset.univ : Finset E).image (s c)
    have hLoad (v : OriginalParallelSlot M.r M.hr c) (hv : v∈U) :
        rankLoad x (Finset.univ.filter (fun a => s c a=v))=1 := by
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
      rw [hCover] at ha
      obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha
      let vv : V := ⟨c,v⟩
      have hEv : vv∈ed a := by
        change (⟨c,v⟩:V)∈ed a
        rw [← he]
        exact hIn c a
      have hV : vv∈P g := Finset.mem_biUnion.mpr ⟨a,hag,hEv⟩
      have hG := (hPlane g hg).2.2.2.2.1 vv hV
      have hSets : (Finset.univ : Finset E).filter (fun a => s c a=v)=
          Finset.univ.filter (fun a => vv∈ed a) := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,hSi]
        exact ⟨congrArg (Sigma.mk c),fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
      rw [hSets]
      apply le_antisymm (hCap vv)
      exact hG.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun e _ _ => hx.1 e))
    have hWeight : rankLoad x Finset.univ=U.card := by
      have hh := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E)) (t := U) (g := s c) (fun a ha =>
        Finset.mem_image.mpr ⟨a,ha,rfl⟩) x
      change (∑ v∈U,rankLoad x (Finset.univ.filter (fun a => s c a=v)))=rankLoad x Finset.univ at hh
      rw [← hh,Finset.sum_congr rfl hLoad]
      simp
    let Full := U.image (rep c)
    have hFullC : Full.card=U.card := Finset.card_image_of_injective _ (hRepInj c)
    have hPres (W : Finset E) :
        M.r c W=M.r c ((W.image (s c)).image (rep c)) := by
      rw [Finset.image_image]
      exact original_slot_representatives_preserve_rank M.r M.hr c (rep c) (hRep c) W
    have hFullI : M.r c Full=Full.card := by
      have hLow := hx.2 c Finset.univ
      rw [hWeight,hPres Finset.univ,← hFullC] at hLow
      exact le_antisymm (M.hr.cardLe c _) (by exact_mod_cast hLow)
    let W := (T.image (s c)).image (rep c)
    have hW : W⊆Full := Finset.image_subset_image (Finset.image_subset_image (Finset.subset_univ _))
    have hh := independent_rank_subsets (M.r c) (M.hr.cardLe c) (M.hr.step c) Full W hW hFullI
    rw [hPres T,hh,Finset.card_image_of_injective _ (hRepInj c)]
    change (T.image (s c)).card=(T.image (fun e => Sigma.mk c (s c e))).card
    have hi : Function.Injective (fun v : OriginalParallelSlot M.r M.hr c => (⟨c,v⟩:V)) :=
      fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hh := Finset.card_image_of_injective (T.image (s c)) hi
    rw [Finset.image_image] at hh
    exact hh.symm
  exact ⟨V,inferInstance,inferInstance,slot,col,G,A,fun _ _ => rfl,hRank,hCover,hDis,hPDis,hEq,
    (fun g hg => (hPlane g hg).1),(fun g hg => (hPlane g hg).2.1),
    (fun g hg => (hPlane g hg).2.2.1),(fun g hg => (hPlane g hg).2.2.2.1),
    (fun g hg => (hPlane g hg).2.2.2.2.2)⟩

#print axioms sparse_exact_equality_rigidity
end
end MatroidBounds
