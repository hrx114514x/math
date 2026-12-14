import Suite.FKSEqualityMinPlanePrice
import Suite.FKSEqualityMinPlaneGeometry
import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A group of original labels, allowing parallel copies. Its distinct
    edge shapes carry a projective plane, the total weight on each
    shape is 1/k, it is isolated in these labels, and its price is flat. -/
def IsSaturatedPlaneGroup (ed : E → Finset V) (x w : E → ℝ) (S : Finset E) : Prop :=
  ∃ k : ℕ,
    (∃ P : SupportedPlane (fun f : ↥(S.image ed) => f.val) (fun _ => 1/(k:ℝ)), P.k=k) ∧
    (∀ B∈S.image ed, (∑ f ∈ S.filter (fun f => ed f=B),x f)=1/(k:ℝ)) ∧
    (∀ f∈S, ∀ g, g∉S → Disjoint (ed f) (ed g)) ∧
    (∀ f∈S, ∀ g∈S, w f=w g)

def minPlaneGroup (ed : E → Finset V) (e : E) : Finset E := open Classical in
  Finset.univ.filter (minPlaneMember ed e)

theorem mem_minPlaneGroup (ed : E → Finset V) (e f : E) :
    f∈minPlaneGroup ed e ↔ minPlaneMember ed e f := by
  classical
  simp [minPlaneGroup]

theorem min_plane_group_certificate (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (hxpos : ∀ e, 0 < x e)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card) :
    e ∈ minPlaneGroup ed e ∧ IsSaturatedPlaneGroup ed x w (minPlaneGroup ed e) := by
  classical
  let S := minPlaneGroup ed e
  have hE : e∈S := (mem_minPlaneGroup ed e e).mpr ⟨rfl,by
    rw [Finset.inter_self]
    exact Finset.card_pos.mp (by have H := hrank e; omega)⟩
  have hgeo : S.image ed=minPlaneShapes ed e := rfl
  refine ⟨hE,⟨(ed e).card,?_,?_,?_,?_⟩⟩
  · change ∃ P : SupportedPlane (fun f : ↥(S.image ed) => f.val) (fun _ => 1/((ed e).card:ℝ)), _
    rw [hgeo]
    exact min_plane_geometric_shapes ed w M x hrank hw ht hx e hmin
  · intro B hB
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hB
    have hf' := (mem_minPlaneGroup ed e f).mp hf
    have hfilter : S.filter (fun j => ed j=ed f) = Finset.univ.filter (fun j => ed j=ed f) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact fun H => H.2
      · intro H
        refine ⟨(mem_minPlaneGroup ed e j).mpr ?_,H⟩
        simpa only [minPlaneMember,H] using hf'
    rw [hfilter,← copyWeight_eval]
    exact min_plane_copy_weight ed w M x hrank hw ht hx e hmin f hf'
  · intro f hf g hg
    exact min_plane_disjoint_outside ed w M x hrank hw ht hx e hmin f g
      ((mem_minPlaneGroup ed e f).mp hf) (fun H => hg ((mem_minPlaneGroup ed e g).mpr H))
      (hxpos g)
  · intro f hf g hg
    exact min_plane_constant_price ed w M x hrank hw ht hx hxpos e hmin f g
      ((mem_minPlaneGroup ed e f).mp hf) ((mem_minPlaneGroup ed e g).mp hg)

/-- Lift a saturation certificate along the embedding of a genuinely
    disjoint restriction. All weighted copy sums are unchanged. -/
theorem saturatedPlaneGroup_lift (ed : E → Finset V) (x w : E → ℝ)
    (H : E → Prop) [DecidablePred H]
    (hD : ∀ e f, H e → ¬H f → Disjoint (ed e) (ed f))
    (S : Finset {e : E // H e})
    (hS : IsSaturatedPlaneGroup (fun e => ed e.val) (fun e => x e.val) (fun e => w e.val) S) :
    IsSaturatedPlaneGroup ed x w (S.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  classical
  let I : {e : E // H e} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let F := S.map I
  have hImage : F.image ed = S.image (fun e => ed e.val) := by
    ext z
    simp only [F,Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨j,⟨e,he,rfl⟩,hj⟩
      exact ⟨e,he,hj⟩
    · rintro ⟨i,hi,hiz⟩
      exact ⟨I i,⟨i,hi,rfl⟩,hiz⟩
  obtain ⟨k,hG,hW,hIso,hPrice⟩ := hS
  refine ⟨k,?_,?_,?_,?_⟩
  · change ∃ P : SupportedPlane (fun f : ↥(F.image ed) => f.val) (fun _ => 1/(k:ℝ)), _
    rwa [hImage]
  · intro B hB
    change B∈F.image ed at hB
    rw [hImage] at hB
    have hF : F.filter (fun j => ed j=B) =
        (S.filter (fun j => ed j.val=B)).map I := by
      ext j
      simp only [F,Finset.mem_filter,Finset.mem_map]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,hib⟩
        exact ⟨i,⟨hi,hib⟩,rfl⟩
      · rintro ⟨i,⟨hi,hib⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,hib⟩
    change (∑ f∈F.filter (fun f => ed f=B),x f)=_
    rw [hF,Finset.sum_map]
    exact hW B hB
  · intro f hf g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
    by_cases H' : H g
    · have Hne : (⟨g,H'⟩ : {e : E // H e})∉S := fun Hs =>
        hg (Finset.mem_map.mpr ⟨⟨g,H'⟩,Hs,rfl⟩)
      exact hIso i hi ⟨g,H'⟩ Hne
    · exact hD i.val g i.property H'
  · intro f hf g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hg
    exact hPrice i hi j hj

#print axioms min_plane_group_certificate
#print axioms saturatedPlaneGroup_lift
end
end FKS
