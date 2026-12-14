import Suite.FKSSamplingCycleArcRoles
import Suite.FKSSamplingTripleMarks

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem actual_sampled_marks_have_no_collisions (ed : E→Finset V) (a b : Finset E)
    (Q : Finset (MatchingLinkComponent ed a b)) (L R : Finset E)
    (mark : MatchingLinkComponent ed a b→(↥a ⊕ ↥b))
    (hOwn : ∀ C∈Q,linkComponentMk ed a b (mark C)=C)
    (hAv : ∀ C∈Q,(mark C).elim (fun e=>e.val∈L) (fun e=>e.val∈R)) :
    Q.card≤L.card+R.card := by
  classical
  let tag (x : ↥a ⊕ ↥b) : E⊕E := Sum.map Subtype.val Subtype.val x
  have H : Function.Injective tag :=
    Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  have hMem (C : MatchingLinkComponent ed a b) (hC : C∈Q) : tag (mark C)∈L.disjSum R := by
    have H' := hAv C hC
    cases HE : mark C with
    | inl e =>
      rw [HE] at H'
      exact Finset.mem_disjSum.mpr (Or.inl ⟨e.val,H',by simp [tag,HE]⟩)
    | inr e =>
      rw [HE] at H'
      exact Finset.mem_disjSum.mpr (Or.inr ⟨e.val,H',by simp [tag,HE]⟩)
  have hCard := Finset.card_le_card_of_injOn (fun C=>tag (mark C)) hMem
    (fun C hC D hD HCD=> (hOwn C hC).symm.trans ((congrArg (linkComponentMk ed a b) (H HCD)).trans (hOwn D hD)))
  rwa [Finset.card_disjSum] at hCard

def samplingAvailableMarkSideLeft (ed : E→Finset V) (a b : Finset E)
    (Q : Finset (MatchingLinkComponent ed a b)) : Finset E := open Classical in
  (a.attach.filter (fun e=>linkComponentMk ed a b (.inl e)∈Q)).image Subtype.val

def samplingAvailableMarkSideRight (ed : E→Finset V) (a b : Finset E)
    (Q : Finset (MatchingLinkComponent ed a b)) : Finset E := open Classical in
  (b.attach.filter (fun e=>linkComponentMk ed a b (.inr e)∈Q)).image Subtype.val

theorem sampling_available_sides_card_eq (ed : E→Finset V) (a b : Finset E)
    (Q : Finset (MatchingLinkComponent ed a b)) :
    (samplingAvailableMarkSideLeft ed a b Q).card+(samplingAvailableMarkSideRight ed a b Q).card =
      ∑ C∈Q,(actualComponentVertices ed a b C).card := by
  classical
  let L := samplingAvailableMarkSideLeft ed a b Q
  let R := samplingAvailableMarkSideRight ed a b Q
  let F : Finset (↥a ⊕ ↥b) := Finset.univ.filter (fun e=>linkComponentMk ed a b e∈Q)
  let tag (x : ↥a ⊕ ↥b) : E⊕E := Sum.map Subtype.val Subtype.val x
  have tagInj : Function.Injective tag := Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  have hSet : F.image tag=L.disjSum R := by
    ext q
    rw [Finset.mem_image,Finset.mem_disjSum]
    constructor
    · rintro ⟨x,Hx,rfl⟩
      have H := (Finset.mem_filter.mp Hx).2
      cases x with
      | inl e => exact Or.inl ⟨e.val,Finset.mem_image.mpr
          ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,H⟩,rfl⟩,rfl⟩
      | inr e => exact Or.inr ⟨e.val,Finset.mem_image.mpr
          ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,H⟩,rfl⟩,rfl⟩
    · rintro (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        exact ⟨Sum.inl j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩,rfl⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        exact ⟨Sum.inr j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩,rfl⟩
  have hF : F.card=∑ C∈Q,(actualComponentVertices ed a b C).card := by
    have HE := Finset.card_eq_sum_card_fiberwise (f:=linkComponentMk ed a b) (s:=F) (t:=Q)
      (fun q hq=>(Finset.mem_filter.mp hq).2)
    rw [HE]
    apply Finset.sum_congr rfl
    intro C hC
    congr 1
    ext z
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,actualComponentVertices]
    exact ⟨And.right,fun H=>⟨H.symm ▸ hC,H⟩⟩
  calc
    L.card+R.card = (L.disjSum R).card := (Finset.card_disjSum _ _).symm
    _ = F.card := by rw [← hSet,Finset.card_image_of_injective _ tagInj]
    _ = _ := hF

/-- Applying the exact graph vertex budget to a qualifying class yields
the manuscript's factor three whenever it contains only nontrivial
components. -/
theorem sampling_nontrivial_available_marks_budget (ed : E→Finset V) (a b : Finset E)
    (Q : Finset (MatchingLinkComponent ed a b))
    (hQ : ∀ C∈Q,3≤(actualComponentVertices ed a b C).card) :
    ((samplingAvailableMarkSideLeft ed a b Q).card:ℝ)+(samplingAvailableMarkSideRight ed a b Q).card≤
      3*(∑ C∈Q,(2*((actualComponentLinks ed a b C).card:ℝ)-((actualComponentVertices ed a b C).card:ℝ))) := by
  have H := sampling_available_sides_card_eq ed a b Q
  have H' := congrArg (fun n : ℕ => (n:ℝ)) H
  push_cast at H'
  rw [H',Finset.mul_sum]
  exact Finset.sum_le_sum (fun C hC=>(component_nontrivial_count_comparison ed a b C (hQ C hC)).1)

#print axioms actual_sampled_marks_have_no_collisions
#print axioms sampling_available_sides_card_eq
#print axioms sampling_nontrivial_available_marks_budget
end
end FKS
