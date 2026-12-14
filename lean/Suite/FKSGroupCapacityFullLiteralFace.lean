import Suite.FKSGroupCapacityFullFace
import Suite.FKSGroupCapacityLiteralEquations

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Literal equations for the full minimal face, with all fixed
coordinates and both types of residual saturation written out. -/
theorem capacity_full_literal_equations (ed : E→Finset V) (b : V→ℕ) (x p : E→ℝ)
    (hx : CapacityFeasible ed b x) :
    let ed' (e : CapacityResidualLabel ed x) := ed e.1
    let x' (e : CapacityResidualLabel ed x) := x e.1
    let b' := capacityResidualBound ed b x
    p∈capacityPrescribedFullFace ed b x ↔
      p∈CapacityLawHull ed b ∧
      (∀ e,x e=0→p e=0) ∧
      (∀ e,(ed e).card=1→x e=1→p e=1) ∧
      (∀ v,(∑ e∈singletonLabels ed' v,x' e)=(b' v:ℝ)→
        (∑ e∈singletonLabels ed' v,p e.1)=(b' v:ℝ)) ∧
      (∀ S,IsCapacityPlaneGroup ed' b' x' (fun _ => 0) S→(∑ e∈S,p e.1)=1) := by
  classical
  let ed' (e : CapacityResidualLabel ed x) := ed e.1
  let x' (e : CapacityResidualLabel ed x) := x e.1
  let b' := capacityResidualBound ed b x
  let p' (e : CapacityResidualLabel ed x) := p e.1
  have hR := capacity_residual_literal_equations ed' b' x' p' (capacityResidual_feasible ed b x hx)
    (fun e => e.2.1)
  dsimp only
  constructor
  · rintro ⟨⟨hH,hFix⟩,hP⟩
    obtain ⟨_,hS,hG⟩ := hR.mp hP
    refine ⟨hH,?_,?_,hS,hG⟩
    · intro e he
      exact (hFix e (fun h => by have H := h.1; rw [he] at H; exact (lt_irrefl _) H)).trans he
    · intro e he hX
      exact (hFix e (fun h => h.2 ⟨he,hX⟩)).trans hX
  · rintro ⟨hH,hZero,hOne,hS,hG⟩
    have hFix (e : E) (h : ¬capacityResidualKeep ed x e) : p e=x e := by
      rcases capacityResidual_outside_binary ed x (fun e => (hx.1 e).1) e h with h₀|⟨h₁,hX⟩
      · exact (hZero e h₀).trans h₀.symm
      · exact (hOne e h₁ hX).trans hX.symm
    have HV : capacityExtendVec (capacityResidualKeep ed x) x p'=p := by
      funext e
      by_cases h : capacityResidualKeep ed x e
      · simp [capacityExtendVec,p',h]
      · simp [capacityExtendVec,h,hFix e h]
    have HP : p'∈CapacityLawHull ed' b' := by
      apply (capacityResidual_hull_iff ed b x hx p').mpr
      change capacityExtendVec (capacityResidualKeep ed x) x p'∈CapacityLawHull ed b
      rw [HV]
      exact hH
    exact ⟨⟨hH,hFix⟩,hR.mpr ⟨HP,hS,hG⟩⟩

#print axioms capacity_full_literal_equations
end
end FKS
