import Suite.FKSEqualityMinPlane

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem extreme_positive_geometry_injective (ed : E → Finset V) (z : E → ℝ)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) :
    Function.Injective (fun e : {e : E // 0 < z e} => ed e.val) := by
  obtain ⟨hz',_⟩ := MatroidBounds.restrict_extreme_to_positive_support ed z hz
  let ed' (e : {e : E // 0 < z e}) := ed e.val
  let z' (e : {e : E // 0 < z e}) := z e.val
  change z' ∈ (fracSet ed').extremePoints ℝ at hz'
  intro e f hh
  apply (feasible_all_columns_independent ed' z' hz' (fun e => e.property)).injective
  funext v
  change ed' e=ed' f at hh
  simp [incidence,hh]

def copyWeight (ed : E → Finset V) (f : E) : (E → ℝ) →L[ℝ] ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g => ed g = ed f), ContinuousLinearMap.proj g

theorem copyWeight_eval (ed : E → Finset V) (f : E) (x : E → ℝ) :
    copyWeight ed f x = ∑ g ∈ Finset.univ.filter (fun g => ed g=ed f), x g := by
  simp [copyWeight,ContinuousLinearMap.sum_apply]

theorem basic_min_plane_copy_weight (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (z : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) (hprice : adjustedPrice ed w z=M)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f : E) (hf : minPlaneMember ed e f) :
    copyWeight ed f z=1/((ed e).card:ℝ) := by
  classical
  obtain ⟨L,a,b,ha,heq,⟨P,hK⟩,hClass,hIso,hCover⟩ :=
    basic_min_plane_member_iff ed w M z hrank hw ht hz hprice e hmin
  obtain ⟨g,hg,hge⟩ := hCover f hf
  have he : z g.val=1/((ed e).card:ℝ) := by
    have H := P.weight_exact ⟨g,hg⟩
    simpa only [hK] using H
  rw [copyWeight_eval,Finset.sum_eq_single g.val]
  · exact he
  · intro j hj hjn
    apply le_antisymm _ (hz.1.1 j)
    by_contra! H
    have Heg : ed j=ed g.val := (Finset.mem_filter.mp hj).2.trans hge.symm
    have HH := extreme_positive_geometry_injective ed z (E:=E) hz
      (show ed (⟨j,H⟩ : {e : E // 0 < z e}).val=ed g.val from Heg)
    exact hjn (congrArg Subtype.val HH)
  · intro H
    exact (H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hge⟩)).elim

/-- The original nonbasic weights on each geometric min-plane line,
    summed over its parallel copies, are exactly 1/k. -/
theorem min_plane_copy_weight (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f : E) (hf : minPlaneMember ed e f) :
    copyWeight ed f x=1/((ed e).card:ℝ) := by
  let L := copyWeight ed f
  let value : ℝ := 1/((ed e).card:ℝ)
  let U : Set (E → ℝ) := L ⁻¹' {value}
  have he (g : E) : (ed g).Nonempty := Finset.card_pos.mp (by have H := hrank g; omega)
  have hE := optimalFracFace_extreme ed w M he ht ⟨x,hx⟩
  exact optimalFracFace_from_basic ed w M he (target:=U)
    (isClosed_singleton.preimage L.continuous)
    ((convex_singleton _).linear_preimage L.toLinearMap)
    (fun z hz => basic_min_plane_copy_weight ed w M z hrank hw ht
      (hE.extremePoints_subset_extremePoints hz) hz.1.2 e hmin f hf) hx

/-- No positive edge outside the min-plane component can touch it in
    the general (not necessarily basic) optimum. -/
theorem min_plane_disjoint_outside (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f g : E) (hf : minPlaneMember ed e f) (hg : ¬minPlaneMember ed e g) (hgx : 0 < x g) :
    Disjoint (ed f) (ed g) := by
  have he (j : E) : (ed j).Nonempty := Finset.card_pos.mp (by have H := hrank j; omega)
  obtain ⟨z,hz,hMz,hZg⟩ := optimalFracFace_basic_with_edge ed w M he ht x hx g hgx
  obtain ⟨L,a,b,ha,heq,⟨P,hK⟩,hClass,hIso,hCover⟩ :=
    basic_min_plane_member_iff ed w M z hrank hw ht hz hMz e hmin
  obtain ⟨j,hj,hje⟩ := hCover f hf
  have hNo : L ⟨g,hZg⟩ ≠ .inl b := fun H => hg ((hClass ⟨g,hZg⟩).mp H)
  have Hd := hIso j ⟨g,hZg⟩ hj hNo
  simpa only [hje] using Hd

#print axioms min_plane_copy_weight
#print axioms min_plane_disjoint_outside
end
end FKS
