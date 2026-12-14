import Suite.PPTV22PerturbationStable
import Mathlib.Analysis.Matrix

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Topology
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ
attribute [local instance] Matrix.normedAddCommGroup

theorem nonseparability_stable_entries (X : C) (h : ¬productSeparable X) :
    ∃ ε : ℝ,0<ε ∧ ∀ Y : C,(∀ p q,‖Y p q-X p q‖<ε) → ¬productSeparable Y := by
  have e : ∀ᶠ Y : C in 𝓝 X,¬productSeparable Y :=
    productSeparable_closed.isOpen_compl.mem_nhds h
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp e
  refine ⟨ε,hε,fun Y HY => he ?_⟩
  rw [dist_eq_norm,Matrix.norm_lt_iff hε]
  exact HY

#print axioms nonseparability_stable_entries
end
end LeanSuite.PPTSlot
