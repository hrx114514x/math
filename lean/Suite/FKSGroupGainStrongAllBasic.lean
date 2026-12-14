import Suite.FKSGroupGainSingletonLift

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Full positive-basic strict statement, allowing singleton
labels in the same original support. -/
theorem gain_cubic_strict_all_positive_basic (ed : E→Finset V) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    ∃ p : Finset E→ℝ,Law ed p ∧
      (∀ e,edgeMass ed x e≤marginal p e) ∧
      (∀ e,2≤(ed e).card→¬HasPositiveLiteralPlane ed x e →
        (1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e≤marginal p e) ∧
      (∀ e,2≤(ed e).card→¬GainSupportedSaturatedPlane ed x e→edgeMass ed x e<marginal p e) := by
  classical
  let ed' (e : BigEdge ed) := ed e.1
  let x' (e : BigEdge ed) := x e.1
  obtain ⟨p,hp,hO,hG,hS⟩ := gain_cubic_positive_basic_strict ed' x'
    (gain_basic_nonsingleton_restriction ed x hx hxp hne) (fun e=>hxp e.1) (fun e=>e.2)
  let z (e : BigEdge ed) := min (marginal p e) (x e.1)
  have Hz (e : BigEdge ed) : 0≤z e ∧ z e≤marginal p e := by
    refine ⟨le_min ?_ (hx.1.1 e.1),min_le_left _ _⟩
    unfold marginal
    exact Finset.sum_nonneg (fun m _=>by split <;> simp [hp.1])
  obtain ⟨q,hq,hZ⟩ := matching_law_thin_to_targets ed' p hp z Hz
  let g (e : E) := if he : 2≤(ed e).card then z ⟨e,he⟩/x e else 1
  have hg (e : E) : 0≤g e ∧ g e≤1 := by
    unfold g
    split
    · rename_i H
      exact ⟨div_nonneg (Hz ⟨e,H⟩).1 (hxp e).le,(div_le_one (hxp e)).mpr (min_le_right _ _)⟩
    · norm_num
  have hg1 (e : E) (he : (ed e).card=1) : g e=1 := by simp [g,he]
  have hQ (e : BigEdge ed) : marginal q e=g e.1*x e.1 := by
    rw [hZ]
    unfold g
    rw [dif_pos e.2,div_mul_cancel₀ _ (hxp e.1).ne']
  obtain ⟨r,hr,hM⟩ := gain_unit_extend_nonsingletons ed x g hne hx.1 hg hg1 q hq hQ
  have Hbig (e : E) (he : 2≤(ed e).card) : marginal r e=z ⟨e,he⟩ := by
    rw [hM]
    unfold g
    rw [dif_pos he,div_mul_cancel₀ _ (hxp e).ne']
  have hLT (e : E) (he : 2≤(ed e).card) : edgeMass ed x e<x e := by
    unfold edgeMass
    exact mul_lt_of_lt_one_left (hxp e) ((discount_nonsingleton_le_two_thirds _ he).trans_lt (by norm_num))
  refine ⟨r,hr,?_,?_,?_⟩
  · intro e
    by_cases he : 2≤(ed e).card
    · rw [Hbig e he]
      exact le_min (hO ⟨e,he⟩) (hLT e he).le
    · have H : (ed e).card=1 := by have := (hne e).card_pos; omega
      rw [hM,hg1 e H,one_mul,edgeMass,H]
      norm_num [discount,rankFactor]
  · intro e he hl
    let e' : BigEdge ed := ⟨e,he⟩
    have HF : ¬HasPositiveLiteralPlane ed' x' e' := fun H=>hl
      (literal_plane_subtype_lift ed x (fun f=>2≤(ed f).card) e' H)
    rw [Hbig e he]
    refine le_min (hG e' HF) ?_
    have HC := (noPlaneGainCoefficient_bounds (1/10^28) (by norm_num) (by norm_num) ed x e (hne e)).2
    rw [noPlaneGainCoefficient,if_pos ⟨he,hl⟩] at HC
    rw [edgeMass,← mul_assoc,mul_comm (1+(1/10^28)/((ed e).card:ℝ)^3)]
    exact mul_le_of_le_one_left (hx.1.1 e) HC
  · intro e he hs
    let e' : BigEdge ed := ⟨e,he⟩
    have HF : ¬GainSupportedSaturatedPlane ed' x' e' := fun H=>hs
      (gain_saturated_plane_subtype_lift ed x (fun f=>2≤(ed f).card) e' H)
    rw [Hbig e he]
    exact lt_min (hS e' HF) (hLT e he)

#print axioms gain_cubic_strict_all_positive_basic
end
end FKS
