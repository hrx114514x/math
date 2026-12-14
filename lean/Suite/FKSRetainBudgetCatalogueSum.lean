import Suite.FKSRetainBudgetCatalogueProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}
attribute [local instance] Classical.propDecidable

theorem sum_by_one_label (labels : Finset C) (label : E → C)
    (P : E → Prop) (active : C → Prop) (w : E → ℝ)
    (hlabel : ∀ e, P e → label e ∈ labels) :
    (∑ c ∈ labels, ∑ e, if P e ∧ label e = c ∧ active c then w e else 0) =
      ∑ e, if P e ∧ active (label e) then w e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases H : P e
  · rw [Finset.sum_eq_single (label e)]
    · simp [H]
    · intro c _ hn
      simp [Ne.symm hn]
    · exact fun hn => (hn (hlabel e H)).elim
  · simp [H]

def RetainedStarCatalogue.leafEdges (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) : Finset E :=
  (B.star ⟨c,hc⟩).two.image Subtype.val

theorem RetainedStarCatalogue.mem_leafEdges (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (e : E) :
    e ∈ B.leafEdges c hc ↔ B.isLeaf e ∧ label e = c := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_,f.2⟩
    rcases f with ⟨u,hu⟩
    change label u = c at hu
    subst c
    exact ⟨hc,hf⟩
  · rintro ⟨⟨h,hmem⟩,he⟩
    subst c
    exact Finset.mem_image.mpr ⟨⟨e,rfl⟩,hmem,rfl⟩

theorem RetainedStarCatalogue.mem_avoidingEdges (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (e : E) :
    e ∈ B.avoidingEdges c hc ↔ B.avoids e ∧ label e = c := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_,f.2⟩
    rcases f with ⟨u,hu⟩
    change label u = c at hu
    subst c
    exact ⟨hc,hf⟩
  · rintro ⟨⟨h,hmem⟩,he⟩
    subst c
    exact Finset.mem_image.mpr ⟨⟨e,rfl⟩,hmem,rfl⟩

theorem RetainedStarCatalogue.sum_leaves_flat (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (w : E → ℝ) :
    (∑ e ∈ (B.star ⟨c,hc⟩).two, w e.1) =
      ∑ e, if B.isLeaf e ∧ label e = c then w e else 0 := by
  classical
  have H : ∑ e ∈ B.leafEdges c hc, w e = ∑ e ∈ (B.star ⟨c,hc⟩).two, w e.1 := by
    unfold RetainedStarCatalogue.leafEdges
    rw [Finset.sum_image]
    exact fun _ _ _ _ hp => Subtype.ext hp
  rw [← H, ← Finset.sum_filter]
  congr 1
  ext e
  simp [B.mem_leafEdges c hc e]

theorem RetainedStarCatalogue.sum_avoids_flat (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (w : E → ℝ) :
    (∑ e ∈ (B.star ⟨c,hc⟩).avoid, w e.1) =
      ∑ e, if B.avoids e ∧ label e = c then w e else 0 := by
  classical
  rw [← B.avoiding_mass_equal c hc, ← Finset.sum_filter]
  congr 1
  ext e
  simp [B.mem_avoidingEdges c hc e]

/-- Disjoint classified stars sum exactly to the original global leaf
and avoiding-edge payments, for any active rule. -/
theorem RetainedStarCatalogue.all_leaves_flat (B : RetainedStarCatalogue ed label)
    (active : C → Prop) (w : E → ℝ) :
    (∑ c : {c : C // c ∈ B.stars},
      if active c.1 then ∑ e ∈ (B.star c).two, w e.1 else 0) =
      ∑ e, if B.isLeaf e ∧ active (label e) then w e else 0 := by
  classical
  calc
    _ = ∑ c : {c : C // c ∈ B.stars},
        ∑ e : E, if B.isLeaf e ∧ label e = c.1 ∧ active c.1 then w e else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases H : active c.1
      · rw [if_pos H, B.sum_leaves_flat c.1 c.2]
        simp [H]
      · simp [H]
    _ = _ := by
      rw [← Finset.sum_subtype B.stars (fun _ => Iff.rfl)
        (fun c => ∑ e : E, if B.isLeaf e ∧ label e = c ∧ active c then w e else 0)]
      exact sum_by_one_label B.stars label B.isLeaf active w (fun e he => he.choose)

theorem RetainedStarCatalogue.all_avoids_flat (B : RetainedStarCatalogue ed label)
    (active : C → Prop) (w : E → ℝ) :
    (∑ c : {c : C // c ∈ B.stars},
      if active c.1 then ∑ e ∈ (B.star c).avoid, w e.1 else 0) =
      ∑ e, if B.avoids e ∧ active (label e) then w e else 0 := by
  classical
  calc
    _ = ∑ c : {c : C // c ∈ B.stars},
        ∑ e : E, if B.avoids e ∧ label e = c.1 ∧ active c.1 then w e else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases H : active c.1
      · rw [if_pos H,B.sum_avoids_flat c.1 c.2]
        simp [H]
      · simp [H]
    _ = _ := by
      rw [← Finset.sum_subtype B.stars (fun _ => Iff.rfl)
        (fun c => ∑ e : E, if B.avoids e ∧ label e = c ∧ active c then w e else 0)]
      exact sum_by_one_label B.stars label B.avoids active w (fun e he => he.choose)

#print axioms RetainedStarCatalogue.all_leaves_flat
#print axioms RetainedStarCatalogue.all_avoids_flat
end
end FKS
