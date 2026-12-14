import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {Y I : Type} [TopologicalSpace Y] [Fintype I] [DecidableEq I]

/-- The uniformity step of the witness lemma. A finite family of
allowed supports covers every point of a fixed nonempty compact set.
Each support weight is the product of its actual positive coordinate
weights. A positive constant independent of the point is obtained as
the minimum of their continuous total weight. -/
theorem compact_cover_weight_bound (K : Set Y) (hK : IsCompact K) (hne : K.Nonempty)
    (G : Finset (Finset I)) (w : I→Y→ℝ) (hw : ∀ i, Continuous (w i))
    (h0 : ∀ i y, 0≤w i y)
    (hcover : ∀ y∈K, ∃ S∈G, ∀ i∈S, 0<w i y) :
    ∃ c : ℝ, 0<c ∧ ∀ y∈K, c ≤ ∑ S∈G, ∏ i∈S, w i y := by
  let f (y : Y) : ℝ := ∑ S∈G, ∏ i∈S, w i y
  have hf : Continuous f := by
    fun_prop
  have fp (y : Y) (hy : y∈K) : 0<f y := by
    obtain ⟨S,hS,hi⟩ := hcover y hy
    have hp : 0 < ∏ i∈S, w i y := Finset.prod_pos hi
    apply hp.trans_le
    exact Finset.single_le_sum (f := fun S : Finset I => ∏ i∈S, w i y)
      (fun T _ => Finset.prod_nonneg (fun i _ => h0 i y)) hS
  obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hne hf.continuousOn
  exact ⟨f y,fp y hy,fun x hx => hm hx⟩

#print axioms compact_cover_weight_bound
end
end LeanSuite.PPTSlot
