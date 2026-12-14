import Suite.FKSEqualityBoundarySelections
import Suite.FKSEqualityBasicLaw
import Suite.FKSEqualityPlaneChoice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem positive_law_has_sample (p : Finset E → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : (∑ s,p s)=1) : ∃ s, 0 < p s := by
  by_contra! H
  have hzero : ∀ s, p s = 0 := fun s => le_antisymm (H s) (hp s)
  simpa [hzero] using hp1

/-- A smallest original edge occurs geometrically in every basic
    optimum, even with arbitrary parallel copies. The proof uses actual
    choices of one line per plane in the original matching problem. -/
theorem min_rank_in_every_basic_optimum (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (z : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) (hprice : adjustedPrice ed w z=M)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card) :
    ∃ f : E, 0 < z f ∧ ed f=ed e := by
  classical
  let Z := {e : E // 0 < z e}
  let edges (i : Z) := ed i.val
  let emb : Z ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨d,_,hwZ,hopt⟩ := restrictedBasicLaw ed w M z hrank hw ht hz hprice
  change EqualityBoundaryLaw edges at d
  change d.w = (fun e : Z => w e.val) at hwZ
  have he (g : E) : (ed g).Nonempty := Finset.card_pos.mp (by have H := hrank g; omega)
  have heZ (g : Z) : (edges g).Nonempty := he g.val
  let v₀ : V := (he e).choose
  obtain ⟨s,hs⟩ := positive_law_has_sample d.law d.law_valid.1 d.law_valid.2.1
  let A := d.assignment heZ s hs
  obtain ⟨c,hc⟩ := A.allTieChoices_nonempty
  let L := A.partLabel c
  let Part (i : ↥s) : Finset E := ((Finset.univ : Finset Z).filter
      (fun v => L v=Sum.inl i.val)).map emb
  have Hopt (f : ↥s → E) (hf : ∀ i, f i∈Part i) :
      MaximalWeight ed w (Finset.univ.image f) := by
    have Hsub (i : ↥s) := Finset.mem_map.mp (hf i)
    let g (i : ↥s) : Z := (Hsub i).choose
    have hg (i : ↥s) : L (g i) = Sum.inl i.val := (Finset.mem_filter.mp (Hsub i).choose_spec.1).2
    have heq (i : ↥s) : emb (g i)=f i := (Hsub i).choose_spec.2
    obtain ⟨hG,hGs⟩ := d.actual_plane_selection_optimal v₀ heZ s hs c hc g hg
    have HE : (Finset.univ.image g).map emb = Finset.univ.image f := by
      ext j
      constructor
      · intro hj
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(heq i).symm⟩
      · intro hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_map.mpr ⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,heq i⟩
    refine ⟨HE ▸ matching_map_subtype ed (Finset.univ.image g) hG.1,fun m hm => ?_⟩
    change matchingScore w m ≤ matchingScore w (Finset.univ.image f)
    rw [← HE,score_map_subtype w,← hwZ,hGs,hopt s hs]
    exact ht m hm
  obtain ⟨i,hi⟩ := positive_edge_hits_entire_plane ed w Part he e (hw e) Hopt
  let X := {g : Z // L g=Sum.inl i.val}
  let edgeX (g : X) := edges g.val
  obtain ⟨P⟩ := d.actual_clique_is_plane v₀ heZ s hs c hc i.val i.property
  change SupportedPlane edgeX (fun e => d.x e.val) at P
  have hiL : L i.val=.inl i.val := A.partLabel_pivot c heZ d.weight_pos
    (d.maximizing s hs).1 i.property
  have hK : (ed e).card ≤ P.k := (hmin i.val.val).trans_eq (P.rank_exact ⟨i.val,hiL⟩)
  have hhit (g : X) : (ed e ∩ edgeX g).Nonempty := hi g.val.val
    (Finset.mem_map.mpr ⟨g.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.property⟩,rfl⟩)
  obtain ⟨j,hj⟩ := projective_k_hit_set_is_line edgeX P.k P.two_le P.rank_exact
    P.label_count P.line_intersection (fun v hv => (P.tight_points v hv).1)
    P.unique_line (ed e) hK hhit
  exact ⟨j.val.val,j.val.property,hj⟩

#print axioms min_rank_in_every_basic_optimum
end
end FKS
