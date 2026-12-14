import Suite.FKSEqualityBasicMinRank

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The ambient edge belongs geometrically to the candidate minimum-rank
    component through the anchor edge. This predicate does not depend
    on the chosen basic optimum. -/
def minPlaneMember (ed : E → Finset V) (e f : E) : Prop :=
  (ed f).card = (ed e).card ∧ (ed f ∩ ed e).Nonempty

theorem basic_min_plane_member_iff (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (z : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) (hprice : adjustedPrice ed w z=M)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card) :
    let Z := {f : E // 0 < z f}
    ∃ (L : Z → Z ⊕ Z) (a b : Z), L a=.inl b ∧ ed a.val = ed e ∧
      (∃ P : SupportedPlane (fun f : {f : Z // L f = .inl b} => ed f.val.val) (fun f => z f.val.val),
        P.k = (ed e).card) ∧
      (∀ f : Z, L f=.inl b ↔ minPlaneMember ed e f.val) ∧
      (∀ f g : Z, L f=.inl b → L g≠.inl b → Disjoint (ed f.val) (ed g.val)) ∧
      (∀ f : E, minPlaneMember ed e f → ∃ g : Z, L g=.inl b ∧ ed g.val=ed f) := by
  classical
  let Z := {f : E // 0 < z f}
  let edges (f : Z) := ed f.val
  obtain ⟨d,hdX,_,_⟩ := restrictedBasicLaw ed w M z hrank hw ht hz hprice
  change EqualityBoundaryLaw edges at d
  change d.x = (fun f : Z => z f.val) at hdX
  obtain ⟨f,hfz,hfEq⟩ := min_rank_in_every_basic_optimum ed w M z hrank hw ht hz hprice e hmin
  let a : Z := ⟨f,hfz⟩
  have haEq : ed a.val=ed e := hfEq
  have hne (g : Z) : (edges g).Nonempty := Finset.card_pos.mp (by
    change 0 < (ed g.val).card
    have H := hrank g.val
    omega)
  let v₀ : V := (hne a).choose
  obtain ⟨s,hs⟩ := positive_law_has_sample d.law d.law_valid.1 d.law_valid.2.1
  let A := d.assignment hne s hs
  obtain ⟨c,hc⟩ := A.allTieChoices_nonempty
  let L := A.partLabel c
  obtain ⟨hCover,hP,hIso,_⟩ := d.actual_plane_partition v₀ hne s hs c hc
  obtain ⟨b,hb,hbL⟩ := hCover a
  change L a=.inl b at hbL
  obtain ⟨P0⟩ := hP b hb
  change SupportedPlane (fun f : {f : Z // L f=.inl b} => edges f.val) (fun f => d.x f.val) at P0
  have haK : (ed e).card=P0.k := by
    have H := P0.rank_exact ⟨a,hbL⟩
    change (ed a.val).card=P0.k at H
    rwa [haEq] at H
  have hTclass (f : Z) : L f=.inl b ↔ minPlaneMember ed e f.val := by
    constructor
    · intro hf
      have hfK := P0.rank_exact ⟨f,hf⟩
      have hh := A.retained_partition c hne d.weight_pos (d.maximizing s hs)
        f a (hf.trans hbL.symm)
      change (ed f.val ∩ ed a.val).Nonempty at hh
      rw [haEq] at hh
      exact ⟨hfK.trans haK.symm,hh⟩
    · intro h
      by_contra hn
      have hd := hIso f a (fun H => hn (H.trans hbL))
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr
        (by simpa [edges,haEq] using h.2)) hd
  have Hiso (f g : Z) (hf : L f=.inl b) (hg : L g≠.inl b) : Disjoint (ed f.val) (ed g.val) :=
    hIso f g (fun H => hg (H.symm.trans hf))
  have hAll (f : E) (hf : minPlaneMember ed e f) : ∃ g : Z, L g=.inl b ∧ ed g.val=ed f := by
    have hr (g : E) : (ed f).card ≤ (ed g).card := hf.1 ▸ hmin g
    obtain ⟨g,hgz,hge⟩ := min_rank_in_every_basic_optimum ed w M z hrank hw ht hz hprice f hr
    refine ⟨⟨g,hgz⟩,(hTclass ⟨g,hgz⟩).mpr ?_,hge⟩
    change minPlaneMember ed e g
    simpa only [minPlaneMember,hge] using hf
  refine ⟨L,a,b,hbL,haEq,?_,hTclass,Hiso,hAll⟩
  refine ⟨⟨P0.k,P0.two_le,P0.rank_exact,fun f => ?_,P0.label_count,P0.point_count,
    P0.line_intersection,fun v hv => ?_,P0.unique_line⟩,haK.symm⟩
  · simpa only [hdX] using P0.weight_exact f
  · simpa only [hdX] using P0.tight_points v hv

#print axioms basic_min_plane_member_iff
end
end FKS
