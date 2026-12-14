import Suite.MatroidV22SparseMixedRefinedModel
import Suite.MatroidV22SparseMixedProductRetained
import Suite.MatroidV22SparseMixedFiber

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false
variable {E B C V : Type} [Fintype E] [Fintype B] [Fintype C] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq C] [DecidableEq V] [Nonempty V] [Nonempty C]

/-- Actual geometry on the product lift at equality, and bijectivity of the projection. -/
theorem sparse_mixed_equality_actual_copy_geometry
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (retained : C → B → Prop) (reserved : C) (hReserved : ∀ b,retained reserved b)
    (adj : C → B → E → V → Prop)
    (hMatch : ∀ c b, ¬retained c b → ∀ S, (∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E → Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S, ∃ v,a e=some v ∧ adj c b e v))
    (x q : E → ℝ) (hx : ∀ e,0<x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hCount : ∀ e, (((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card:ℝ)≤
      (Fintype.card C:ℝ)/1000)
    (hq : ∀ e,0<q e)
    (hOpt : ∀ S,commonRankIndependent (sparseDirectRank part r) S → rankLoad q S≤1)
    (hValue : Critical.objective q x=d) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (π : F→E) (rc : C×B→Finset F→ℕ)
      (slot : C→F→V) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (s : C→F→W) (col : W→C) (G : Finset F) (A : F→Finset F),
      let part' (c : C) := part c ∘ π
      let ed (a : F) := (Finset.univ : Finset C).image (fun c => s c a)
      let L (g : F) := (A g).image ed
      let P (g : F) := (A g).biUnion ed
      Function.Bijective π ∧
      (∀ c f,¬retained c (part c (π f)) → adj c (part c (π f)) (π f) (slot c f)) ∧
      (∀ c b S,retained c b → rc (c,b) S=r (c,b) (S.image π)) ∧
      (∀ c b S,¬retained c b → rc (c,b) S=(S.image (slot c)).card) ∧
      (∀ c a,col (s c a)=c) ∧
      (∀ c T,sparseDirectRank part' rc c T=(T.image (s c)).card) ∧
      Finset.univ=G.biUnion A ∧ Set.PairwiseDisjoint (↑G : Set F) A ∧
      Set.PairwiseDisjoint (↑G : Set F) P ∧
      (∀ g∈G,∀ e∈A g,q (π e)=q (π g)) ∧
      (∀ g∈G,(L g).card=d*d) ∧
      (∀ g∈G,∀ l∈L g,∀ m∈L g,l≠m → (l∩m).card=1) ∧
      (∀ g∈G,∀ c,((P g).filter (fun v => col v=c)).card=d) ∧
      (∀ g∈G,∀ v∈P g,∀ w∈P g,col v≠col w → ∃! l,l∈L g ∧ v∈l ∧ w∈l) ∧
      (∀ g∈G,∀ l∈L g,rankLoad (x ∘ π) ((A g).filter (fun e => ed e=l))=1/(d:ℝ)) := by
  classical
  obtain ⟨w,hw,hRow,hTag,hCap,hUpdate,hRet⟩ := sparse_mixed_transversal_product_support_retained part r hr retained adj
    (fun c b hb S hS => (hMatch c b hb S hS).mp) x hx hFeas
  let F := {a : E × (C → B × V) // 0<w a}
  let y (f : F) := w f.val
  let π (f : F) := f.val.1
  let slot (c : C) (f : F) := (f.val.2 c).2
  let tag (c : C) (f : F) := f.val.2 c
  let part' (c : C) := part c ∘ π
  let mass (e : E) (c : C) (p : B × V) :=
    ∑ a : C → B × V, if a c=p then w (e,a) else 0
  let rc (i : C × B) (S : Finset F) :=
    if retained i.1 i.2 then r i (S.image π) else (S.image (slot i.1)).card
  have hMarg := sparse_positive_copy_marginals w x mass hw hRow (fun _ _ _ => rfl)
  have hFit (e : E) : rankLoad y (Finset.univ.filter (fun f => π f=e))=x e := hMarg.1 e
  have hTaggedCap (c : C) (b : B) (v : V) (hb : ¬retained c b) :
      rankLoad y (Finset.univ.filter (fun f => tag c f=(b,v)))≤1 := by
    rw [hMarg.2 c (b,v)]
    have hh := hCap c b v hb
    rw [Fintype.sum_prod_type] at hh
    exact hh
  have hPull := sparse_parallel_copy_rank_axioms r hr π
  have hSlotR (c : C) := sparse_resolved_slot_rank_axioms (slot c)
  have hRc : FiniteRankAxioms rc := by
    constructor
    · intro i; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.zero i
      · simpa [rc,h] using (hSlotR i.1).zero ()
    · intro i S; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.cardLe i S
      · simpa [rc,h] using (hSlotR i.1).cardLe () S
    · intro i f; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.singleton i f
      · simpa [rc,h] using (hSlotR i.1).singleton () f
    · intro i A B hAB; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.mono i hAB
      · simpa [rc,h] using (hSlotR i.1).mono () hAB
    · intro i A B; by_cases h : retained i.1 i.2
      · simpa [rc,h] using hPull.submod i A B
      · simpa [rc,h] using (hSlotR i.1).submod () A B
  have hy (c : C) (S : Finset F) : rankLoad y S≤sparseDirectRank part' rc c S := by
    rw [← sparse_direct_volume_partition (part' c) y S]
    unfold sparseDirectRank
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b _
    let T := S.filter (fun f => part' c f=b)
    change rankLoad y T≤rc (c,b) T
    by_cases h : retained c b
    · have h0 : rankLoad x (T.image π)≤r (c,b) (T.image π) := by
        have hR : sparseDirectRank part r c (T.image π)=r (c,b) (T.image π) :=
          direct_sum_same_part_rank (part c) (fun b' => r (c,b')) _ (fun _ => rfl)
            (fun _ => hr.zero _) (T.image π) b (fun e he => by
              obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
              exact (Finset.mem_filter.mp hf).2)
        rw [← hR]
        exact hFeas c _
      have hMass : rankLoad y T ≤ rankLoad x (T.image π) := by
        have hFit' (A : Finset F) : rankLoad y A =
            ∑ e ∈ A.image π, rankLoad y (A.filter (fun f => π f=e)) :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) y).symm
        rw [hFit']
        apply Finset.sum_le_sum
        intro e _
        rw [← hFit e]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun f _ _ => f.property.le)
      simpa [rc,h] using hMass.trans h0
    · have hIm : (T.image (tag c)).card=(T.image (slot c)).card := by
        have hEq : T.image (tag c)=(T.image (slot c)).image (fun v => (b,v)) := by
          rw [Finset.image_image]
          apply Finset.image_congr
          intro f hf
          exact Prod.ext ((hTag f.val f.property c).1.trans ((Finset.mem_filter.mp hf).2)) rfl
        rw [hEq,Finset.card_image_of_injective]
        exact fun _ _ e => congrArg Prod.snd e
      have hMass : rankLoad y T≤(T.image (tag c)).card := by
        have hVol : rankLoad y T =
            ∑ p ∈ T.image (tag c), rankLoad y (T.filter (fun f => tag c f=p)) :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) y).symm
        rw [hVol,show ((T.image (tag c)).card:ℝ)=∑ p ∈ T.image (tag c), (1:ℝ) by simp]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
        have hTag' : tag c f=(b,slot c f) :=
          Prod.ext ((hTag f.val f.property c).1.trans ((Finset.mem_filter.mp hf).2)) rfl
        rw [hTag']
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun g _ _ => g.property.le)).trans
          (hTaggedCap c b (slot c f) h)
      simpa [rc,h,hIm] using hMass
  obtain ⟨M,hM⟩ := sparse_resolved_copy_model part' rc slot hRc retained
    (fun c b h S => by simp [rc,h]) d hd hK (fun f => hCount (π f))
  have hxM : y∈commonRankSet M.r := ⟨fun f => f.property.le,fun c T => (hM c T).symm ▸ hy c T⟩
  have hOpt' (S : Finset F) (hS : commonRankIndependent M.r S) : rankLoad (q ∘ π) S≤1 := by
    have hS' (c : C) : sparseDirectRank part' rc c S=S.card := (hM c S).symm.trans (hS c)
    obtain ⟨hi,hObj⟩ := sparse_mixed_copy_projection π part r hr rc hRc retained reserved hReserved
      slot adj (fun c b h S => by simp [rc,h]) (fun c b h S => by simp [rc,h])
      (fun c f h => (hTag f.val f.property c).2 h)
      (fun c b h S hS a ha hA => (hMatch c b h S hS).mpr ⟨a,ha,hA⟩) S hS' q
    rw [← hObj]
    exact hOpt _ hi
  have hValue' : Critical.objective (q ∘ π) y=d := by
    change (∑ f : F,q (π f)*y f)=d
    rw [sparse_copy_fractional_objective π x q y hFit]
    exact hValue
  obtain ⟨W,hFW,hDW,s,col,G,A,hCol,hR,hCover,hDis,hDisP,hConst,hLines,hInter,hPoints,hPairs,hMass⟩ :=
    sparse_exact_equality_rigidity M d hd hK y (q ∘ π) hxM (fun f => f.property)
      (fun f => hq (π f)) hOpt' hValue'
  letI : Fintype W := hFW
  letI : DecidableEq W := hDW
  have hPairRank (a b : F) (h : π a=π b) (c : C) :
      M.r c {a,b}=rc (c,part c (π a)) {a,b} := by
    rw [hM]
    apply direct_sum_same_part_rank (part' c) (fun b' => rc (c,b')) _ (fun _ => rfl) (fun _ => hRc.zero _) _ _
    intro f hf
    rw [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rfl
    · exact congrArg (part c) h.symm
  have hAgree (a b : F) (h : π a=π b) (c : C) (hh : a.val.2 c=b.val.2 c) : M.r c {a,b}≤1 := by
    rw [hPairRank a b h]
    by_cases ht : retained c (part c (π a))
    · rw [show rc (c,part c (π a)) {a,b}=r (c,part c (π a)) (({a,b} : Finset F).image π) by simp [rc,ht]]
      rw [Finset.image_insert,Finset.image_singleton,← h]
      simpa [hr.singleton]
    · have hSlotEq : slot c a=slot c b := congrArg Prod.snd hh
      simp [rc,ht,hSlotEq]
  have hDiff (a b : F) (h : π a=π b) (c : C) (hh : a.val.2 c≠b.val.2 c) : M.r c {a,b}>1 := by
    rw [hPairRank a b h]
    have ht : ¬retained c (part c (π a)) := by
      intro hret
      apply hh
      have hp := b.property
      change 0<w (π b,b.val.2) at hp
      rw [← h] at hp
      exact hRet (π a) a.val.2 b.val.2 c a.property hp hret
    have hSlotDiff : slot c a≠slot c b := by
      intro hslot
      apply hh
      exact Prod.ext (((hTag a.val a.property c).1).trans ((congrArg (part c) h).trans
        ((hTag b.val b.property c).1).symm)) hslot
    simp [rc,ht,hSlotDiff]
  have hRigid (a b : F) (i j l : C) (hij : i≠j)
      (hi : s i a=s i b) (hj : s j a=s j b) : s l a=s l b := by
    apply sparse_mixed_equality_forbids_two_slot_agreements G A s col hCol hCover hDisP
      (fun g hg a ha b hb h => hInter g hg _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) h)
      a b i j l hij hi hj
  have hInj : Function.Injective π := by
    apply sparse_mixed_product_fibers_injective w hUpdate (by omega) M.r s hR
    · intro a b h c hc
      convert hAgree a b h c hc using 2 <;> (ext z; simp)
    · intro a b h c hc
      convert hDiff a b h c hc using 2 <;> (ext z; simp)
    · exact hRigid
  have hSurj (e : E) : ∃ f,π f=e := by
    apply Classical.byContradiction
    intro hn
    have hE : Finset.univ.filter (fun f => π f=e)=(∅ : Finset F) :=
      by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro f hf
        exact hn ⟨f,(Finset.mem_filter.mp hf).2⟩
    have hh := hFit e
    rw [hE] at hh
    have hh' : 0=x e := by simpa [rankLoad] using hh
    exact (hx e).ne' hh'.symm
  have hyEq (f : F) : y f=x (π f) := by
    have hS : Finset.univ.filter (fun a => π a=π f)={f} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => hInj h,congrArg π⟩
    have hh := hFit (π f)
    rw [hS] at hh
    simpa [rankLoad] using hh
  refine ⟨F,inferInstance,inferInstance,π,rc,slot,W,inferInstance,inferInstance,s,col,G,A,
    ⟨hInj,hSurj⟩,(fun c f h => (hTag f.val f.property c).2 h),?_,?_,hCol,?_,
    hCover,hDis,hDisP,hConst,hLines,hInter,hPoints,hPairs,?_⟩
  · intro c b S h
    simp [rc,h]
  · intro c b S h
    simp [rc,h]
  · intro c S
    exact (hM c S).symm.trans (hR c S)
  · intro g hg l hl
    have hyEq' : y=x ∘ π := funext hyEq
    rw [← hyEq']
    exact hMass g hg l hl

#print axioms sparse_mixed_equality_actual_copy_geometry
end
end MatroidBounds
