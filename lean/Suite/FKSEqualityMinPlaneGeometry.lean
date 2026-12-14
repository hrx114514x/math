import Suite.FKSEqualityMinPlaneWeights
import Suite.FKSEqualityPlaneReindex

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def minPlaneShapes (ed : E → Finset V) (e : E) : Finset (Finset V) := open Classical in
  (Finset.univ.filter (minPlaneMember ed e)).image ed

/-- On the original nonbasic positive-price restriction, the actual
    distinct shapes of the minimum-rank component constitute a plane.
    Includes parallel copies, which need not themselves be independent. -/
theorem min_plane_geometric_shapes (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card) :
    ∃ P : SupportedPlane (fun f : ↥(minPlaneShapes ed e) => f.val)
        (fun _ => 1/((ed e).card:ℝ)), P.k = (ed e).card := by
  classical
  have he (j : E) : (ed j).Nonempty := Finset.card_pos.mp (by have H := hrank j; omega)
  have hEx := optimalFracFace_extreme ed w M he ht ⟨x,hx⟩
  obtain ⟨z,hz⟩ := (optimalFracFace_compact ed w M he).extremePoints_nonempty ⟨x,hx⟩
  have hz' := hEx.extremePoints_subset_extremePoints hz
  obtain ⟨L,a,b,ha,heq,⟨P,hK⟩,hClass,hIso,hCover⟩ :=
    basic_min_plane_member_iff ed w M z hrank hw ht hz' hz.1.2 e hmin
  let Z := {f : E // 0 < z f}
  let C := {f : Z // L f=.inl b}
  let G := ↥(minPlaneShapes ed e)
  let shape (f : C) : Finset V := ed f.val.val
  let val (f : C) : ℝ := z f.val.val
  let toShape (f : C) : G :=
    ⟨shape f,Finset.mem_image.mpr
      ⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hClass f.val).mp f.property⟩,rfl⟩⟩
  have hinj : Function.Injective toShape := by
    intro f g h
    apply Subtype.ext
    apply extreme_positive_geometry_injective ed z hz'
    exact congrArg Subtype.val h
  have hsur : Function.Surjective toShape := by
    intro g
    obtain ⟨j,hj,hjs⟩ := Finset.mem_image.mp g.property
    obtain ⟨f,hf,hff⟩ := hCover j (Finset.mem_filter.mp hj).2
    exact ⟨⟨f,hf⟩,Subtype.ext (hff.trans hjs)⟩
  let eqv : C ≃ G := Equiv.ofBijective toShape ⟨hinj,hsur⟩
  let p : SupportedPlane shape val := P
  let q := p.reindex shape val eqv.symm
  have hShape (g : G) : (shape ∘ eqv.symm) g=g.val := by
    have H := congrArg Subtype.val (eqv.apply_symm_apply g)
    exact H
  have hshape : shape ∘ eqv.symm = (fun g : G => g.val) := funext hShape
  have hval : val ∘ eqv.symm = (fun _ : G => 1/((ed e).card:ℝ)) := by
    funext g
    have H := P.weight_exact (eqv.symm g)
    simpa only [Function.comp_apply,hK] using H
  have hkq : q.k=(ed e).card := hK
  have hRank : ∀ f : G, (f.val).card=q.k := by
    intro f
    exact (congrArg Finset.card (hShape f)).symm.trans (q.rank_exact f)
  refine ⟨⟨q.k,q.two_le,hRank,fun _ => by rw [hkq],
      q.label_count,?_,?_,?_,?_⟩,hkq⟩
  · simpa only [hshape] using q.point_count
  · simpa only [hshape] using q.line_intersection
  · simpa only [hshape,hval] using q.tight_points
  · simpa only [hshape] using q.unique_line

#print axioms min_plane_geometric_shapes
end
end FKS
