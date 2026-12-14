import Suite.MatroidV10RigidityFullGroup
import Suite.MatroidV10RigidityGoodFamilies
import Suite.MatroidV10RigidityTraceSeparates

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C D : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype D]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

theorem actual_clipped_near_group_is_good
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (B : C → Type) [∀ c, DecidableEq (B c)] (part : ∀ c, E → B c)
    (simple : E → Prop) (one : ∀ c, B c → Prop)
    (block : D → Finset E) (hTrace : Function.Injective (traceLinear block))
    (hBlock : ∀ e f, (∀ c, part c e=part c f) → ∀ t, e∈block t ↔ f∈block t)
    (x y : E → ℝ) (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e ∧ y e≤x e)
    (hCap : ∀ c b, one c b → rankLoad x (Finset.univ.filter (fun e => part c e=b))≤1)
    (ed : E → Finset V) (col : V → C) (F : Finset E) (p : E) (hp : p∈F) (hs : simple p)
    (hEdge : ∀ e∈F, (ed e).card=d+1)
    (hColor : ∀ e∈F, ∀ c, ∃! v, v∈ed e ∧ col v=c)
    (hInter : ∀ e∈F, ∀ f∈F, ∃ v, v∈ed e ∧ v∈ed f)
    (hSlotPart : ∀ e∈F, ∀ f∈F, ∀ v, v∈ed e → v∈ed f → part (col v) e=part (col v) f)
    (hSlotCap : ∀ v, rankLoad y (F.filter (fun e => v∈ed e))≤1)
    (hNear : (d:ℝ)-rankLoad y F < 1/(2*((d:ℝ)+1))) :
    ∃ G : GoodRankGroup B part (fun e => 1/(2*((d:ℝ)+1)) < x e) simple one,
      G.labels=F ∧ G.pivot=p ∧
      ∀ e∈F, ∀ v∈ed e, 1-((d:ℝ)-rankLoad y F) ≤ rankLoad y (F.filter (fun f => v∈ed f)) := by
  classical
  let T : Type := {e : E // e ∈ F}
  letI : Fintype T := Fintype.ofFinset F (fun _ => Iff.rfl)
  let A (e : T) := ed e.val
  let w (e : T) := y e.val
  have hu : (Finset.univ : Finset T) = F.subtype (fun e => e∈F) := by
    ext e
    simp only [Finset.mem_univ,Finset.mem_subtype,true_iff]
    exact (@Finset.mem_subtype E (fun e => e∈F) _ F e).2 e.property
  have hRow (v : V) : rankLoad w (FKS.vertexRow A v) =
      rankLoad y (F.filter (fun e => v∈ed e)) := by
    unfold rankLoad FKS.vertexRow
    rw [Finset.sum_filter,Finset.sum_filter,hu]
    rw [Finset.sum_subtype_eq_sum_filter (fun e : E => if v∈ed e then y e else 0)]
    simp [Finset.filter_eq_self.mpr (fun _ h => h)]
  have hW : (∑ e : T,w e)=rankLoad y F := by
    change (∑ e : T,y e.val)=_
    rw [hu,Finset.sum_subtype_eq_sum_filter y]
    simp [rankLoad,Finset.filter_eq_self.mpr (fun _ h => h)]
  have hDistinct : Function.Injective A := by
    intro e f hEq
    apply Subtype.ext
    apply injective_traces_separate_labels block hTrace
    apply hBlock
    intro c
    obtain ⟨v,hv,_⟩ := hColor e.val e.property c
    have hh := hSlotPart e.val e.property f.val f.property v hv.1
      (show v∈A f by rw [← hEq]; exact hv.1)
    obtain ⟨hM,hc'⟩ := hv
    rw [hc'] at hh
    exact hh
  have hw : w ∈ FKS.fracSet A := by
    refine ⟨fun e => (hy e.val).1,?_⟩
    intro v
    change rankLoad w (FKS.vertexRow A v)≤1
    rw [hRow]
    exact hSlotCap v
  have hg := rigidity_full_good_group A col d hd hColors (fun e => hEdge e.val e.property)
    (fun e => hColor e.val e.property) (fun e f => hInter e.val e.property f.val f.property)
    hDistinct w hw (by rwa [hW])
  have hSl (e : E) (he : e∈F) (v : V) (hv : v∈ed e) :
      1-((d:ℝ)-rankLoad y F) ≤ rankLoad y (F.filter (fun f => v∈ed f)) := by
    have hh := hg.2 ⟨e,he⟩ v hv
    rwa [hRow,hW] at hh
  refine ⟨⟨F,p,hp,hs,?_,?_,?_⟩,rfl,rfl,hSl⟩
  · intro e he
    exact (hg.1 ⟨e,he⟩).trans_le (hy e).2
  · intro e he f hf
    obtain ⟨v,hv,hvf⟩ := hInter e he f hf
    exact ⟨col v,hSlotPart e he f hf v hv hvf⟩
  · intro e he c hc f hfLarge hf
    obtain ⟨v,hv,hVc⟩ := hColor e he c
    let U := F.filter (fun g => v∈ed g)
    let L := Finset.univ.filter (fun g => part c g=part c e)
    apply near_saturated_rank_one_captures x hx L U F _ (Finset.filter_subset _ _) (hCap c _ hc)
      (1/(2*((d:ℝ)+1))) _ f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩) hfLarge
    · intro g hg
      obtain ⟨hg₁,hg₂⟩ := Finset.mem_filter.mp hg
      have hh := hSlotPart g hg₁ e he v hg₂ hv.1
      rw [hv.2] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    · exact (sub_lt_sub_left hNear 1).trans_le
        ((hSl e he v hv.1).trans (Finset.sum_le_sum (fun g _ => (hy g).2)))

#print axioms actual_clipped_near_group_is_good
end
end MatroidBounds
