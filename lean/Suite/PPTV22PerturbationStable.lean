import Suite.PPTV22SeparableCompact

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

theorem productSeparable_closed : IsClosed {X:C | productSeparable X} := by
  rw [← closure_subset_iff_isClosed]
  intro X hX
  let b := |X.trace.re|+1
  have b0 : 0<b := by dsimp [b]; positivity
  have bX : X.trace.re<b := by dsimp [b]; linarith [le_abs_self X.trace.re]
  have cc : Continuous (fun Y : C => Y.trace.re) := by unfold Matrix.trace; fun_prop
  let U : Set C := {Y | Y.trace.re<b}
  have oU : IsOpen U := isOpen_lt cc continuous_const
  have memU : X∈U := bX
  have localC : X ∈ closure ({Y:C | productSeparable Y} ∩ U) := by
    exact oU.closure_inter ⟨hX,memU⟩
  let V : Set C := (fun Y : C => b⁻¹•Y) ⁻¹' convexHull ℝ (localUnitProjectors A B)
  have cV : IsClosed V := (compact_finiteDimensional_convexHull compact_localUnitProjectors).isClosed.preimage
    (continuous_const.smul continuous_id)
  have sub : {Y:C | productSeparable Y}∩U ⊆ V := by
    intro Y hy
    exact in_normalized_compact_hull Y b b0 hy.2.le hy.1
  exact (bounded_sep_iff b b0 X bX.le).mpr (closure_minimal sub cV localC)

theorem nonseparability_stable_identity (X : C) (hn : ¬productSeparable X) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, |t|<δ → ¬productSeparable (X+t•(1:C)) := by
  have hc : Continuous (fun t : ℝ => X+t•(1:C)) := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, ¬productSeparable (X+t•(1:C)) := by
    change (fun t : ℝ => X+t•(1:C)) ⁻¹' ({X:C | productSeparable X}ᶜ) ∈ 𝓝 0
    apply hc.continuousAt.preimage_mem_nhds
    apply productSeparable_closed.isOpen_compl.mem_nhds
    simpa only [Set.mem_compl_iff,Set.mem_setOf_eq,zero_smul,add_zero] using hn
  obtain ⟨δ,δp,hδ⟩ := Metric.eventually_nhds_iff.mp h0
  exact ⟨δ,δp,fun t ht => hδ (by simpa [Real.dist_eq] using ht)⟩

#print axioms productSeparable_closed
#print axioms nonseparability_stable_identity
end
end LeanSuite.PPTSlot
