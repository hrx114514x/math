import Suite.FKSEqualityZeroPrice
import Suite.FKSEqualityPrescribedFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def extendSupportProfile (H : E → Prop) [DecidablePred H] (p : {e // H e} → ℝ) (e : E) : ℝ :=
  if h : H e then p ⟨e,h⟩ else 0

theorem lawHull_restrict_labels (ed : E → Finset V) (p : E → ℝ) (hp : p∈LawHull ed)
    (H : E → Prop) [DecidablePred H] :
    (fun e : {e // H e} => p e.val) ∈ LawHull (fun e => ed e.val) := by
  classical
  obtain ⟨r,hr,hm⟩ := hp
  let sample (m : Finset E) := m.subtype H
  refine ⟨pushWeights sample r,pushWeights_law (fun e : {e // H e} => ed e.val) sample r
    hr.1 hr.2.1 (fun m h => matching_subtype_restrict ed m (hr.2.2 m h) H),fun e => ?_⟩
  change marginal (pushWeights sample r) e = p e.val
  rw [pushWeights_marginal,← hm (e : E)]
  simp only [sample,Finset.mem_subtype,marginal]

theorem lawHull_extend_labels (ed : E → Finset V) (H : E → Prop) [DecidablePred H]
    (p : {e // H e} → ℝ) (hp : p∈LawHull (fun e => ed e.val)) :
    extendSupportProfile H p ∈ LawHull ed := by
  classical
  obtain ⟨r,hr,hm⟩ := hp
  let I : {e // H e} ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let sample (m : Finset {e // H e}) := m.map I
  refine ⟨pushWeights sample r,pushWeights_law ed sample r hr.1 hr.2.1
    (fun m h => matching_map_subtype ed m (hr.2.2 m h)),fun e => ?_⟩
  rw [pushWeights_marginal]
  by_cases h : H e
  · let e' : {e // H e} := ⟨e,h⟩
    have hM (m : Finset {e // H e}) : e∈sample m ↔ e'∈m := by
      constructor
      · intro he
        obtain ⟨j,hj,hje⟩ := Finset.mem_map.mp he
        have hJ : j=e' := Subtype.ext hje
        simpa only [hJ] using hj
      · intro he
        exact Finset.mem_map.mpr ⟨e',he,rfl⟩
    simp only [hM,extendSupportProfile,dif_pos h]
    exact hm e'
  · have hM (m : Finset {e // H e}) : e∉sample m := by
      intro he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
      exact h j.property
    simp only [hM,if_false,Finset.sum_const_zero,extendSupportProfile,dif_neg h]

theorem lawHull_profile_nonneg (ed : E → Finset V) (p : E → ℝ) (hp : p∈LawHull ed) (e : E) :
    0 ≤ p e := by
  obtain ⟨r,hr,hm⟩ := hp
  rw [← hm e,marginal]
  exact Finset.sum_nonneg (fun m _ => by by_cases h : e∈m <;> simp [h,hr.1 m])

theorem zero_x_discount (ed : E → Finset V) (x : E → ℝ) (hx : Feasible ed x) (e : E)
    (h : ¬0 < x e) : edgeMass ed x e=0 := by
  simp [edgeMass,le_antisymm (le_of_not_gt h) (hx.1 e)]

def supportedPrescribedFace (ed : E → Finset V) (x : E → ℝ) : Set (E → ℝ) := open Classical in
  {p ∈ LawHull ed | (∀ e, x e=0 → p e=0) ∧
    (fun e : {e // 0 < x e} => p e.val) ∈
      prescribedFace (fun e => ed e.val) (fun e => x e.val)}

#print axioms lawHull_restrict_labels
#print axioms lawHull_extend_labels
end
end FKS
