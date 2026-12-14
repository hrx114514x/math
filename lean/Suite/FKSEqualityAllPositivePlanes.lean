import Suite.FKSEqualityPlaneGroups

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] [Fintype V]

theorem positive_nonsingleton_optimum_planes_by_card (n : ℕ) :
    ∀ (E : Type) [DecidableEq E] [Fintype E], Fintype.card E=n →
      ∀ (ed : E → Finset V) (x w : E → ℝ) (M : ℝ),
      (∀ e, 2 ≤ (ed e).card) → (∀ e, 0 < x e) → (∀ e, 0 < w e) →
      (∀ m, Matching ed m → matchingScore w m ≤ M) → x ∈ optimalFracFace ed w M →
      ∀ e, ∃ S : Finset E, e∈S ∧ IsSaturatedPlaneGroup ed x w S := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro E de fe hcard ed x w M hr hx hw ht hface e
      obtain ⟨f,_,hMin⟩ := Finset.exists_min_image (Finset.univ : Finset E)
        (fun f => (ed f).card) ⟨e,Finset.mem_univ _⟩
      let S := minPlaneGroup ed f
      have he (g : E) : (ed g).Nonempty := Finset.card_pos.mp (by have H := hr g; omega)
      obtain ⟨hf,hS⟩ := min_plane_group_certificate ed w M x hr hw ht hface hx
        f (fun g => hMin g (Finset.mem_univ _))
      change f∈S at hf
      change IsSaturatedPlaneGroup ed x w S at hS
      by_cases heS : e∈S
      · exact ⟨S,heS,hS⟩
      have hIso (i j : E) (hi : i∉S) (hj : ¬ j∉S) : Disjoint (ed i) (ed j) :=
        (hS.choose_spec.2.2.1 j (not_not.mp hj) i hi).symm
      let X := {j : E // j∉S}
      let edgeX (j : X) := ed j.val
      let x' (j : X) := x j.val
      let w' (j : X) := w j.val
      have hsmall : Fintype.card X < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (not_not.mpr hf)
      obtain ⟨A,hA,hbound⟩ := optimalFracFace_restrict_disjoint ed w M he ht x hface
        (fun j => j∉S) hIso
      obtain ⟨T,heT,htT⟩ := ih (Fintype.card X) hsmall X rfl edgeX x' w' A
        (fun j => hr j.val) (fun j => hx j.val) (fun j => hw j.val)
        hbound hA ⟨e,heS⟩
      refine ⟨T.map ⟨Subtype.val,Subtype.val_injective⟩,Finset.mem_map.mpr ⟨⟨e,heS⟩,heT,rfl⟩,?_⟩
      exact saturatedPlaneGroup_lift ed x w (fun j => j∉S) hIso T htT

/-- Full positive-price, positive-weight unit-capacity nonsingleton
    classification without any basicity or no-parallel constraint. -/
theorem positive_nonsingleton_optimum_planes {E : Type} [DecidableEq E] [Fintype E]
    (ed : E → Finset V) (x w : E → ℝ) (M : ℝ)
    (hr : ∀ e, 2 ≤ (ed e).card) (hx : ∀ e, 0 < x e) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M) (hface : x ∈ optimalFracFace ed w M) :
    ∀ e, ∃ S : Finset E, e∈S ∧ IsSaturatedPlaneGroup ed x w S :=
  positive_nonsingleton_optimum_planes_by_card (Fintype.card E) E rfl ed x w M hr hx hw ht hface

#print axioms positive_nonsingleton_optimum_planes
end
end FKS
