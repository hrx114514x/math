import Suite.MatroidV22SparseMixedEqualityGeometry
import Suite.MatroidV22SparseMixedBoostedChoice
import Suite.MatroidV22SparseMixedReroute
import Suite.MatroidV10RankRealizer

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySimpa false
variable {E B C V : Type} [Fintype E] [Fintype B] [Fintype C] [Fintype V]
  [DecidableEq E] [DecidableEq B] [DecidableEq C] [DecidableEq V] [Nonempty V] [Nonempty C]

/-- Corollary 7 on the original restriction: every original color rank is represented by slots via the bijection, not merely ranks of the lift. -/
theorem sparse_mixed_equality_original_geometry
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
      let ed (a : F) := (Finset.univ : Finset C).image (fun c => s c a)
      let L (g : F) := (A g).image ed
      let P (g : F) := (A g).biUnion ed
      Function.Bijective π ∧
      (∀ c f,¬retained c (part c (π f)) → adj c (part c (π f)) (π f) (slot c f)) ∧
      (∀ c b S,retained c b → rc (c,b) S=r (c,b) (S.image π)) ∧
      (∀ c b S,¬retained c b → rc (c,b) S=(S.image (slot c)).card) ∧
      (∀ c a,col (s c a)=c) ∧
      (∀ c (T : Finset F),sparseDirectRank part r c (T.image π)=(T.image (s c)).card) ∧
      Finset.univ=G.biUnion A ∧ Set.PairwiseDisjoint (↑G : Set F) A ∧
      Set.PairwiseDisjoint (↑G : Set F) P ∧
      (∀ g∈G,∀ e∈A g,q (π e)=q (π g)) ∧
      (∀ g∈G,(L g).card=d*d) ∧
      (∀ g∈G,∀ l∈L g,∀ m∈L g,l≠m → (l∩m).card=1) ∧
      (∀ g∈G,∀ c,((P g).filter (fun v => col v=c)).card=d) ∧
      (∀ g∈G,∀ v∈P g,∀ w∈P g,col v≠col w → ∃! l,l∈L g ∧ v∈l ∧ w∈l) ∧
      (∀ g∈G,∀ l∈L g,rankLoad (x ∘ π) ((A g).filter (fun e => ed e=l))=1/(d:ℝ)) := by
  classical
  obtain ⟨F,hFF,hDF,π,rc,slot,W,hFW,hDW,s,col,G,A,hπ,hAdj,hRet,hRes,hCol,hR,hCover,hDis,
    hDP,hConst,hL,hMeet,hPt,hPair,hMass⟩ := sparse_mixed_equality_actual_copy_geometry
      part r hr retained reserved hReserved adj hMatch x q hx hFeas d hd hK hCount hq hOpt hValue
  letI : Fintype F := hFF
  letI : DecidableEq F := hDF
  letI : Fintype W := hFW
  letI : DecidableEq W := hDW
  let sRank := sparseDirectRank (fun c => part c ∘ π) rc
  let ed (f : F) := (Finset.univ : Finset C).image (fun c => s c f)
  let price (f : F) := q (π f)
  have hRc : FiniteRankAxioms rc := by
    let A' (i : C×B) (S : Finset F) := r i (S.image π)
    have hA := sparse_parallel_copy_rank_axioms r hr π
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨c,b⟩; by_cases h : retained c b
      · rw [hRet _ _ _ h]; exact hA.zero _
      · rw [hRes _ _ _ h]; exact (sparse_resolved_slot_rank_axioms (slot c)).zero ()
    · rintro ⟨c,b⟩ S; by_cases h : retained c b
      · rw [hRet _ _ _ h]; exact hA.cardLe _ _
      · rw [hRes _ _ _ h]; exact (sparse_resolved_slot_rank_axioms (slot c)).cardLe () _
    · rintro ⟨c,b⟩ a; by_cases h : retained c b
      · rw [hRet _ _ _ h]; exact hA.singleton _ _
      · rw [hRes _ _ _ h]; exact (sparse_resolved_slot_rank_axioms (slot c)).singleton () _
    · rintro ⟨c,b⟩ S T hST; by_cases h : retained c b
      · rw [hRet _ _ _ h,hRet _ _ _ h]; exact hA.mono _ hST
      · rw [hRes _ _ _ h,hRes _ _ _ h]; exact (sparse_resolved_slot_rank_axioms (slot c)).mono () hST
    · rintro ⟨c,b⟩ S T; by_cases h : retained c b
      · simp only [hRet _ _ _ h]; exact hA.submod _ _ _
      · simp only [hRes _ _ _ h]; exact (sparse_resolved_slot_rank_axioms (slot c)).submod () _ _
  have hMassG (g : F) (hg : g∈G) : rankLoad (x ∘ π) (A g)=d := by
    have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    rw [show rankLoad (x ∘ π) (A g)=∑ l∈(A g).image ed,rankLoad (x ∘ π) ((A g).filter (fun e => ed e=l)) from
      (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem ed hf) (x ∘ π)).symm]
    rw [Finset.sum_congr rfl (fun l hl => hMass g hg l hl)]
    simp only [Finset.sum_const,nsmul_eq_mul,hL g hg,Nat.cast_mul]
    field_simp
  have hNorm : ∑ j∈G,price j=1 := by
    have hV : Critical.objective price (x ∘ π)=(d:ℝ) := by
      unfold Critical.objective
      have hp : (Finset.univ : Finset F).image π=Finset.univ :=
        Finset.eq_univ_of_forall (fun e => by obtain ⟨a,rfl⟩ := hπ.2 e; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      change (∑ a : F,q (π a)*x (π a))=d
      have hh := Finset.sum_image (s := (Finset.univ : Finset F))
        (f := fun e => q e*x e) (fun a _ b _ h => hπ.1 h)
      rw [hp] at hh
      exact hh.symm.trans hValue
    have hEq : Critical.objective price (x ∘ π)=(d:ℝ)*(∑ j∈G,price j) := by
      unfold Critical.objective
      rw [hCover,Finset.sum_biUnion hDis,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      calc
        _ = ∑ a∈A g,price g*(x ∘ π) a :=
          Finset.sum_congr rfl (fun a ha => by rw [show price a=price g from hConst g hg a ha])
        _ = price g*rankLoad (x ∘ π) (A g) := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hMassG g hg,mul_comm]
    have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    rw [hV] at hEq
    apply (mul_right_inj' hd0.ne').mp
    simpa using hEq.symm
  have hPairRank (c : C) (a b : F) (h : part c (π a)=part c (π b))
      (hr' : ¬retained c (part c (π a))) :
      (s c a=s c b ↔ slot c a=slot c b) := by
    have hh : sRank c {a,b}=rc (c,part c (π a)) {a,b} := by
      apply direct_sum_same_part_rank (part c ∘ π) (fun b' => rc (c,b')) _ (fun _ => rfl) (fun _ => hRc.zero _) _ _
      intro f hf
      rw [Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with rfl|rfl
      · rfl
      · exact h.symm
    rw [show sRank c {a,b}=(({a,b} : Finset F).image (s c)).card from hR c _,hRes _ _ _ hr'] at hh
    constructor
    · intro he
      have hle : (({a,b}:Finset F).image (slot c)).card≤1 := by rw [← hh]; simp [he]
      exact Finset.card_le_one.mp hle _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
        _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · intro he
      have hle : (({a,b}:Finset F).image (s c)).card≤1 := by rw [hh]; simp [he]
      exact Finset.card_le_one.mp hle _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
        _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hUnique (c : C) (f : F) (hret : ¬retained c (part c (π f))) (v : V)
      (hv : adj c (part c (π f)) (π f) v) : v=slot c f := by
    apply Classical.byContradiction
    intro hne
    let Bv := (Finset.univ : Finset F).filter (fun a => part c (π a)=part c (π f) ∧ slot c a=v)
    let ω : Option W := if h : Bv.Nonempty then some (s c h.choose) else none
    have hω : ω≠some (s c f) := by
      unfold ω
      split
      · rename_i h
        have ht := (Finset.mem_filter.mp h.choose_spec).2
        intro hh
        exact hne (ht.2.symm.trans ((hPairRank c h.choose f ht.1 (ht.1.symm ▸ hret)).mp (Option.some.inj hh)))
      · simp
    have hω' (a : F) (hp : part c (π a)=part c (π f)) (hva : slot c a=v) : ω=some (s c a) := by
      have ha : a∈Bv := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hva⟩
      have hn : Bv.Nonempty := ⟨a,ha⟩
      have ht := (Finset.mem_filter.mp hn.choose_spec).2
      unfold ω
      rw [dif_pos hn]
      exact congrArg some ((hPairRank c hn.choose a (ht.1.trans hp.symm) (ht.1.symm ▸ hret)).mpr (ht.2.trans hva.symm))
    have hf' : f∈G.biUnion A := by rw [← hCover]; exact Finset.mem_univ _
    obtain ⟨g,hg,hf⟩ := Finset.mem_biUnion.mp hf'
    obtain ⟨S,hS,hObj,hGood,hMinus,hAvoid⟩ := sparse_mixed_boosted_choice s col hCol G A price d
      (by omega) (by omega) hDis hConst (fun e => hq (π e)) g f hg hf c ω hω hDP hMeet hPt
      (fun j hj v hv w hw h => ((hPair j hj v hv w hw h).exists))
    have hInd := sparse_mixed_alternative_neighbor_reroute π hπ.1 part r hr rc hRc retained slot adj
      hRet hRes hAdj (fun c b hb T hT => (hMatch c b hb T hT).mpr) S f hS c v hret hv
      (fun c' hc' => (hR c' S).trans (Finset.card_image_of_injOn (hGood c' hc')))
      ((hR c (S.erase f)).trans (Finset.card_image_of_injOn hMinus))
      (fun a ha hne hp hv' => hAvoid a ha hne (hω' a hp hv'))
    have hL := hOpt (S.image π) hInd
    unfold rankLoad at hL
    rw [Finset.sum_image (fun a _ b _ h => hπ.1 h)] at hL
    change rankLoad price S≤1 at hL
    rw [hObj,hNorm] at hL
    linarith only [hL,hq (π f)]
  have hEqRank (c : C) (S : Finset F) :
      sparseDirectRank part r c (S.image π)=sRank c S := by
    let R (c : C) (S : Finset F) := sparseDirectRank part r c (S.image π)
    have hA := sparse_parallel_copy_rank_axioms (fun p : C×Unit => sparseDirectRank part r p.1)
      (show FiniteRankAxioms (fun p : C×Unit => sparseDirectRank part r p.1) from
        let H := sparse_direct_rank_axioms part r hr
        ⟨fun p => H.zero p.1,fun p => H.cardLe p.1,fun p => H.singleton p.1,
          fun p _ _ h => H.mono p.1 h,fun p => H.submod p.1⟩) π
    have hB := sparse_direct_rank_axioms (fun c => part c ∘ π) rc hRc
    apply congrFun (rank_eq_of_same_independence (R c) (sRank c) (hA.zero (c,())) (hB.zero c)
      (fun _ _ h => hA.mono (c,()) h) (fun _ _ h => hB.mono c h)
      (hA.submod (c,())) (hB.submod c) (hA.step (c,())) (hB.step c) ?_) S
    intro T
    have hCard := Finset.card_image_of_injective T hπ.1
    change sparseDirectRank part r c (T.image π)=T.card ↔ sparseDirectRank _ rc c T=T.card
    rw [← hCard,sparse_direct_rank_independent_iff part r hr]
    rw [hCard,sparse_direct_rank_independent_iff _ rc hRc]
    constructor
    · intro h b
      let U := T.filter (fun a => part c (π a)=b)
      have hh := h b
      change r (c,b) ((T.image π).filter (fun e => part c e=b))=_ at hh
      rw [← sparse_copy_image_component] at hh
      change rc (c,b) U=U.card
      by_cases hb : retained c b
      · rw [hRet _ _ _ hb,hh,Finset.card_image_of_injective _ hπ.1]
      · rw [hRes _ _ _ hb]
        apply Finset.card_image_of_injOn
        obtain ⟨a,ha,hAdj'⟩ := (hMatch c b hb _ (fun e he => (Finset.mem_filter.mp he).2)).mp (h b)
        have hAS (f : F) (hf : f∈U) : a (π f)=some (slot c f) := by
          have hf' := Finset.mem_filter.mp hf
          have hmem : π f∈(T.image π).filter (fun e => part c e=b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf'.1,hf'.2⟩
          obtain ⟨v,hv,hv'⟩ := hAdj' (π f) hmem
          have hV := hUnique c f (hf'.2.symm ▸ hb) v (hf'.2.symm ▸ hv')
          exact hv.trans (congrArg some hV)
        intro f hf g hg hfg
        apply hπ.1
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2⟩)
          ((hAS f hf).trans ((congrArg some hfg).trans (hAS g hg).symm))
    · intro h b
      let U := T.filter (fun a => part c (π a)=b)
      rw [← sparse_copy_image_component]
      change r (c,b) (U.image π)=(U.image π).card
      have hh := h b
      change rc (c,b) U=U.card at hh
      by_cases hb : retained c b
      · rw [← hRet _ _ _ hb,hh,Finset.card_image_of_injective _ hπ.1]
      · have hs := Finset.card_image_iff.mp ((hRes c b U hb).symm.trans hh)
        obtain ⟨a,ha,hA'⟩ := sparse_copy_resolved_matching π (slot c) (adj c b) U
          (fun _ _ _ _ h => hπ.1 h) hs (fun f hf => by
            have hh := (Finset.mem_filter.mp hf).2
            simpa only [hh] using hAdj c f (hh.symm ▸ hb))
        exact (hMatch c b hb _ (fun e he => by
          obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp hf).2)).mpr ⟨a,ha,hA'⟩
  exact ⟨F,hFF,hDF,π,rc,slot,W,hFW,hDW,s,col,G,A,hπ,hAdj,hRet,hRes,hCol,
    (fun c T => (hEqRank c T).trans (hR c T)),hCover,hDis,hDP,hConst,hL,hMeet,hPt,hPair,hMass⟩

#print axioms sparse_mixed_equality_original_geometry
end
end MatroidBounds
