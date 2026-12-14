import Suite.MatroidV22PrivateLocalizationPrices
import Suite.MatroidV10PrivateWeightedAssembly
import Suite.MatroidV10SlotCapacity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C G : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C] [DecidableEq G]

/-- The actual residual rank representation yields the weighted bound
after localization. Zero weights and unblocked labels that carry
zero residual mass require no artificial positivity assumption. -/
theorem private_localization_weighted_bound
    (r : C→Finset E→ℕ)
    (h0 : ∀ c,r c ∅=0)
    (hm : ∀ c,∀ ⦃S T⦄,S⊆T → r c S≤r c T)
    (hs : ∀ c S T,r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (hc : ∀ c S,r c S≤S.card)
    (d : ℕ) (hd : 0<d) (hK : Fintype.card C=d+1)
    (z : E→ℝ) (hz : ∀ e,0≤z e) (hFeas : ∀ c S,rankLoad z S≤r c S)
    (groups : Finset G) (A : G→Finset E)
    (q : E→ℝ) (p : G→ℝ) (hq : ∀ e,0≤q e) (hp : ∀ g∈groups,0<p g)
    (hLarge : ∀ g∈groups,2<rankLoad z (A g))
    (hUnit : ∀ g∈groups,∀ e∈A g,q e=p g)
    (hLocal : ∀ e,(∀ c,r c {e}=1) → ∃! g,g∈groups ∧ ∀ a∈A g,∃ c,r c {e,a}≤1)
    (hSelf : ∀ g∈groups,∀ a∈A g,∀ b∈A g,∃ c,r c {a,b}≤1)
    (hBound : ∀ g∈groups,∀ e,(∀ c,r c {e}=1) → (∀ a∈A g,∃ c,r c {e,a}≤1) → q e≤p g)
    (hPair : ∀ g∈groups,∀ e f,(∀ c,r c {e,f}=2) →
      (∀ a∈A g,∃ c,r c {e,a}≤1) → (∀ a∈A g,∃ c,r c {f,a}≤1) → q e+q f≤p g) :
    (∑ e : E,z e*q e)≤(d:ℝ)*(∑ g∈groups,p g) := by
  classical
  let U := (Finset.univ : Finset E).filter (fun e => 0<z e)
  let X := {e // e∈U}
  let J := {g // g∈groups}
  letI : Fintype X := Fintype.ofFinset U (fun _ => Iff.rfl)
  letI : Fintype J := Fintype.ofFinset groups (fun _ => Iff.rfl)
  let emb : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let R (c : C) (S : Finset X) := r c (S.map emb)
  let x (e : X) := z e.val
  have hx (e : X) : 0<x e := (Finset.mem_filter.mp e.property).2
  have hZ (e : X) (c : C) : r c {e.val}=1 := by
    have hf := hFeas c {e.val}
    simp only [rankLoad,Finset.sum_singleton] at hf
    have hp : 0<r c {e.val} := by exact_mod_cast (hx e).trans_le hf
    have hC := hc c ({e.val}:Finset E)
    simp only [Finset.card_singleton] at hC
    omega
  have hR : FiniteRankAxioms R := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro c; simpa [R] using h0 c
    · intro c S; simpa [R] using hc c (S.map emb)
    · intro c e; simpa [R,emb] using hZ e c
    · intro c S T hh; exact hm c (Finset.map_subset_map.mpr hh)
    · intro c S T; simpa [R,Finset.map_union,Finset.map_inter] using hs c (S.map emb) (T.map emb)
  have hSubFeas (c : C) (S : Finset X) : rankLoad x S≤R c S := by
    have hf := hFeas c (S.map emb)
    simpa [R,rankLoad,x,emb,Finset.sum_map] using hf
  let V := Sigma (OriginalParallelSlot R hR)
  letI : Fintype V := Fintype.ofFinite V
  let color (v : V) := v.1
  let slot (c : C) (e : X) : V := ⟨c,originalParallelSlot R hR c e⟩
  let ed (e : X) := (Finset.univ : Finset C).image (fun c => slot c e)
  have hSlot (c : C) (e : X) : slot c e∈ed e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hEd (v : V) (e : X) : v∈ed e ↔ slot (color v) e=v := by
    constructor
    · intro h
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      rfl
    · intro h; rw [← h]; exact hSlot _ _
  have hCard (e : X) : (ed e).card=d+1 := by
    unfold ed
    rw [Finset.card_image_of_injective _ (fun _ _ he => congrArg color he),Finset.card_univ,hK]
  have hMatch (e : X) (c : C) : ∃! v,v∈ed e ∧ color v=c := by
    refine ⟨slot c e,⟨hSlot c e,rfl⟩,?_⟩
    intro v hv
    have hh := (hEd v e).mp hv.1
    rw [hv.2] at hh
    exact hh.symm
  have hPar (c : C) (a b : X) : slot c a=slot c b ↔ R c {a,b}≤1 := by
    rw [← original_parallel_slot_eq_iff R hR c a b]
    unfold slot
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,congrArg (Sigma.mk c)⟩
  have hCap (v : V) : rankLoad x (Finset.univ.filter (fun e => v∈ed e))≤1 := by
    let t := original_parallel_slot_surjective R hR (color v) v.2
    obtain ⟨a,ha⟩ := t
    let S := (Finset.univ : Finset X).filter (fun e => v∈ed e)
    have hEq : slot (color v) a=v := by cases v; simp_all [slot,color]
    have hh : R (color v) (∅∪S)≤R (color v) ∅+1 :=
      rank_of_one_contracted_slot (R (color v)) ∅ (hR.mono (color v))
        (hR.submod (color v)) a (by simp [hR.singleton,hR.zero]) S (by
          intro e he
          have h1 := (hEd v e).mp (Finset.mem_filter.mp he).2
          have h2 := (hPar (color v) e a).mp (h1.trans hEq.symm)
          simpa [hR.zero] using h2)
    simp [hR.zero] at hh
    exact (hSubFeas _ S).trans (by exact_mod_cast hh)
  let assign (e : X) : J := ⟨(hLocal e.val (hZ e)).choose,(hLocal e.val (hZ e)).choose_spec.1.1⟩
  have hMeet (e : X) : ∀ a∈A (assign e).val,∃ c,r c {e.val,a}≤1 :=
    (hLocal e.val (hZ e)).choose_spec.1.2
  let unit (g : J) := Finset.univ.filter (fun e : X => e.val∈A g.val)
  have hA (g : J) : unit g⊆Finset.univ.filter (fun e => assign e=g) := by
    intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    exact ((hLocal e.val (hZ e)).choose_spec.2 g.val
      ⟨g.property,hSelf g.val g.property e.val (Finset.mem_filter.mp he).2⟩).symm
  have hU (g : J) : rankLoad x (unit g)=rankLoad z (A g.val) := by
    have hM : (unit g).map emb=(A g.val).filter (fun a => 0<z a) := by
      ext a
      constructor
      · intro h
        obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2,hx e⟩
      · intro h
        have he := Finset.mem_filter.mp h
        let e : X := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.2⟩⟩
        exact Finset.mem_map.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.1⟩,rfl⟩
    have hh : rankLoad z ((unit g).map emb)=rankLoad x (unit g) := by simp [rankLoad,x,emb,Finset.sum_map]
    rw [← hh,hM]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hN
    exact le_antisymm (le_of_not_gt (fun hw => hN (Finset.mem_filter.mpr ⟨ha,hw⟩))) (hz a)
  have hCompatible (e f : X) (hh : Disjoint (ed e) (ed f)) (c : C) : r c {e.val,f.val}=2 := by
    have hN : ¬R c {e,f}≤1 := fun hp => (Finset.disjoint_left.mp hh) (hSlot c e)
      (((hPar c e f).mpr hp).symm ▸ hSlot c f)
    have hP : R c {e,f}=r c {e.val,f.val} := by simp [R,emb,Finset.map_insert]
    have hC := hc c ({e.val,f.val}:Finset E)
    have hCc := Finset.card_insert_le e.val ({f.val}:Finset E)
    rw [Finset.card_singleton] at hCc
    omega
  have hW := private_weighted_assignment_assembly ed color d hd hMatch hCard x hx hCap
    assign unit (fun e => q e.val) (fun g => p g.val) (fun e => hq e.val) (fun g => hp g.val g.property)
    hA (fun g => hU g ▸ hLarge g.val g.property)
    (fun g e he => hUnit g.val g.property e.val (Finset.mem_filter.mp he).2)
    (fun e => hBound (assign e).val (assign e).property e.val (hZ e) (hMeet e))
    (fun e f he hf => hPair (assign e).val (assign e).property e.val f.val
      (hCompatible e f hf) (hMeet e) (he.symm ▸ hMeet f))
  have hLeft : (∑ e : X,x e*q e.val)=∑ e : E,z e*q e := by
    have hUniv : (Finset.univ : Finset X)=U.attach := Finset.attach_eq_univ.symm
    rw [hUniv]
    change (∑ e ∈ U.attach,z e.val*q e.val)=_
    rw [Finset.sum_attach U (fun a => z a*q a)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e he hN
    have hZ : z e=0 := le_antisymm (le_of_not_gt (fun ht => hN
      (Finset.mem_filter.mpr ⟨he,ht⟩))) (hz e)
    rw [hZ,zero_mul]
  have hRight : (∑ g : J,p g.val)=∑ g∈groups,p g := by
    rw [← Finset.attach_eq_univ (s := groups),Finset.sum_attach groups p]
  rw [hLeft,hRight] at hW
  exact hW

#print axioms private_localization_weighted_bound
end
end MatroidBounds
