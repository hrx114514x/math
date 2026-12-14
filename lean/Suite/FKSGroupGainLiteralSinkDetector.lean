import Suite.FKSGroupGainBalancedSink

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Membership in the original supported plane is exactly
reachability from any one of its lines in the representative graph.
This realizes the manuscript's sink-SCC detection certificate. -/
theorem gain_plane_is_literal_sink_component (ed : E→Finset V) (S : Finset E)
    (k : ℕ) (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hPk : P.k=k)
    (r : E→V) (hi : Function.Injective r) (hr : ∀ e,r e∈ed e) :
    ∀ a∈S,∀ b, Relation.ReflTransGen (fun e f=>r f∈ed e) a b ↔ b∈S := by
  classical
  let R (e f : E) := r f∈ed e
  let w (e f : ↥S) : ℕ := if R e.val f.val then 1 else 0
  obtain ⟨hExhaust,hSink⟩ := gain_plane_representatives_exhaust ed S k P r hi hr
  have hOut (e : ↥S) : (∑ f,w e f)=k := by
    let B := (Finset.univ : Finset ↥S).filter (fun f=>R e.val f.val)
    have hB : B.card=∑ f,w e f := Finset.card_filter _ _
    let g (f : ↥S) := r f.val
    have hg : Function.Injective g := hi.comp Subtype.val_injective
    have hEq : B.image g=ed e.val := by
      ext v
      constructor
      · rintro hv
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hf).2
      · intro hv
        have hV : v∈planeGround ed S := Finset.mem_biUnion.mpr ⟨e.val,e.property,hv⟩
        rw [← hExhaust] at hV
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hV
        exact Finset.mem_image.mpr
          ⟨⟨f,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    rw [← hB,← Finset.card_image_of_injective B hg,hEq]
    exact (P.rank_exact e).trans hPk
  have hIn (f : ↥S) : (∑ e,w e f)=k := by
    let ed' (e : ↥S) := ed e.val
    have hV : r f.val∈usedVertices ed' := by
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hr f.val⟩
    have hRow := ((P.tight_points (r f.val) hV).1).trans hPk
    rw [vertexRow,Finset.card_filter] at hRow
    exact hRow
  have hMeet (e f : ↥S) : ∃ g,0<w e g ∧ 0<w f g := by
    have H : (ed e.val∩ed f.val).Nonempty := by
      by_cases he : e=f
      · rw [he,Finset.inter_self]
        exact ⟨r f.val,hr f.val⟩
      · exact Finset.card_pos.mp (by rw [P.line_intersection e f he]; decide)
    obtain ⟨v,hv⟩ := H
    have hE := (Finset.mem_inter.mp hv).1
    have hF := (Finset.mem_inter.mp hv).2
    have hV : v∈planeGround ed S := Finset.mem_biUnion.mpr ⟨e.val,e.property,hE⟩
    rw [← hExhaust] at hV
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hV
    exact ⟨⟨g,hg⟩,by simp [w,R,hE],by simp [w,R,hF]⟩
  intro a ha b
  constructor
  · intro hab
    induction hab with
    | refl => exact ha
    | tail _ hp ih => exact hSink _ ih _ hp
  · intro hb
    have HH := strongly_connected_of_balanced_common_successor w k hOut hIn hMeet
      (⟨a,ha⟩ : ↥S) (⟨b,hb⟩ : ↥S)
    have hmove (c d : ↥S) (H : Relation.ReflTransGen (fun e f=>0<w e f) c d) :
        Relation.ReflTransGen R c.val d.val := by
      induction H with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs hi =>
        apply Relation.ReflTransGen.tail hi
        by_contra H
        simpa [w,H] using hs
    exact hmove _ _ HH

/-- Two different supported planes for a common basic support cannot
share a point: every shared point has one representative label,
and the label's reachable set recovers either plane. -/
theorem gain_distinct_planes_disjoint_points (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (S T : Finset E) (hs : S≠T) (k l : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ))) (hPk : P.k=k)
    (Q : SupportedPlane (fun e : ↥T=>ed e.val) (fun _=>1/(l:ℝ))) (hQl : Q.k=l) :
    Disjoint (planeGround ed S) (planeGround ed T) := by
  obtain ⟨r,hi,hr⟩ := gain_actual_tight_representatives ed x hx hxp
  have hS := (gain_plane_representatives_exhaust ed S k P r hi (fun e=>(hr e).1)).1
  have hT := (gain_plane_representatives_exhaust ed T l Q r hi (fun e=>(hr e).1)).1
  rw [Finset.disjoint_left]
  intro v hvS hvT
  rw [← hS] at hvS
  rw [← hT] at hvT
  obtain ⟨a,ha,haV⟩ := Finset.mem_image.mp hvS
  obtain ⟨b,hb,hbV⟩ := Finset.mem_image.mp hvT
  have HAB := hi (haV.trans hbV.symm)
  subst b
  apply hs
  ext e
  exact (gain_plane_is_literal_sink_component ed S k P hPk r hi (fun e=>(hr e).1) a ha e).symm.trans
    (gain_plane_is_literal_sink_component ed T l Q hQl r hi (fun e=>(hr e).1) a hb e)

#print axioms gain_plane_is_literal_sink_component
#print axioms gain_distinct_planes_disjoint_points
end
end FKS
