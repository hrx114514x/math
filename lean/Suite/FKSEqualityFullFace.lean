import Suite.FKSEqualityMinimalFace
import Suite.FKSEqualitySupportProfile

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem supportedPrescribedFace_reverse_open_segment (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (p : E → ℝ) (hp : p∈supportedPrescribedFace ed x) :
    ∃ q∈LawHull ed, edgeMass ed x∈openSegment ℝ p q := by
  classical
  let H (e : E) : Prop := 0 < x e
  let X := {e : E // H e}
  let ed' (e : X) := ed e.val
  let x' (e : X) := x e.val
  let p' (e : X) := p e.val
  have Hfe : Feasible ed' x' := feasible_subtype ed x hx H
  obtain ⟨q,hq,⟨a,b,ha,hb,hab,hs⟩⟩ := prescribedFace_reverse_open_segment ed' x'
    (fun e => he e.val) Hfe (fun e => e.property) p' hp.2.2
  refine ⟨extendSupportProfile H q,lawHull_extend_labels ed H q hq,⟨a,b,ha,hb,hab,?_⟩⟩
  funext e
  by_cases he' : H e
  · have HS := congrFun hs (⟨e,he'⟩ : X)
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,extendSupportProfile,dif_pos he',p',ed',x',
      edgeMass] using HS
  · have hx0 : x e=0 := le_antisymm (le_of_not_gt he') (hx.1 e)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,extendSupportProfile,dif_neg he',
      hp.2.1 e hx0,zero_x_discount ed x hx e he',mul_zero,add_zero]

theorem supportedPrescribedFace_extreme (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) :
    IsExtreme ℝ (LawHull ed) (supportedPrescribedFace ed x) := by
  classical
  let H (e : E) : Prop := 0 < x e
  let X := {e : E // H e}
  let ed' (e : X) := ed e.val
  let x' (e : X) := x e.val
  have Hfe : Feasible ed' x' := feasible_subtype ed x hx H
  have HE := (prescribedFace_minimal_positive ed' x' (fun e => he e.val) Hfe
    (fun e => e.property)).1
  refine ⟨fun _ h => h.1,?_⟩
  rintro p hp q hq z hz ⟨a,b,ha,hb,hab,hs⟩
  let p' (e : X) := p e.val
  let q' (e : X) := q e.val
  let z' (e : X) := z e.val
  have hs' : z'∈openSegment ℝ p' q' := by
    refine ⟨a,b,ha,hb,hab,?_⟩
    funext e
    exact congrFun hs e.val
  have hPQ := HE.2 (lawHull_restrict_labels ed p hp H) (lawHull_restrict_labels ed q hq H) hz.2.2 hs'
  have Hzero (e : E) (he : x e=0) : p e=0 ∧ q e=0 := by
    have Hp := lawHull_profile_nonneg ed p hp e
    have Hq := lawHull_profile_nonneg ed q hq e
    have hS := congrFun hs e
    change a*p e+b*q e=z e at hS
    rw [hz.2.1 e he] at hS
    constructor
    · apply le_antisymm _ Hp
      by_contra! hP
      exact (add_pos_of_pos_of_nonneg (mul_pos ha hP) (mul_nonneg hb.le Hq)).ne' hS
    · apply le_antisymm _ Hq
      by_contra! hQ
      exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le Hp) (mul_pos hb hQ)).ne' hS
  exact ⟨⟨hp,fun e he => (Hzero e he).1,hPQ.1⟩,⟨hq,fun e he => (Hzero e he).2,hPQ.2⟩⟩

/-- All positive-support saturated components and zero coordinates
    give exactly the minimal face of the original finite matching
    polytope. Includes parallel labels and arbitrary zeros. -/
theorem FKS_unit_minimal_face (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) :
    IsExtreme ℝ (LawHull ed) (supportedPrescribedFace ed x) ∧
    edgeMass ed x∈supportedPrescribedFace ed x ∧
    ∀ T : Set (E → ℝ), IsExtreme ℝ (LawHull ed) T → edgeMass ed x∈T →
      supportedPrescribedFace ed x⊆T := by
  classical
  let H (e : E) : Prop := 0 < x e
  let X := {e : E // H e}
  let ed' (e : X) := ed e.val
  let x' (e : X) := x e.val
  have Hfe : Feasible ed' x' := feasible_subtype ed x hx H
  refine ⟨supportedPrescribedFace_extreme ed x he hx,?_,?_⟩
  · refine ⟨general_nonuniform_FKS ed he x hx,fun e he => by simp [edgeMass,he],?_⟩
    exact discount_mem_prescribedFace ed' x' (fun j => he j.val) Hfe
  · intro T hT hy p hp
    obtain ⟨q,hq,hseg⟩ := supportedPrescribedFace_reverse_open_segment ed x he hx p hp
    exact (hT.2 hp.1 hq hy hseg).1

#print axioms FKS_unit_minimal_face
end
end FKS
