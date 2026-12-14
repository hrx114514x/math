import Suite.PrattResumeW2QuantizedGrid

namespace Pratt
open MeasureTheory Set
open scoped Classical Topology ENNReal
noncomputable section

/-- A finite measurable partition by continuity sets, labeled by
grid locations that uniformly round a prescribed set. -/
structure PrattNullQuantizer (μ : Measure ℝ) (R δ : ℝ) (S : Set ℝ) where
  I : Type
  finite : Fintype I
  t : ℝ→I
  z : I→ℝ
  measurableFibers : ∀ i,MeasurableSet (t ⁻¹' {i})
  nullFibers : ∀ i, μ (frontier (t ⁻¹' {i}))=0
  span : ∀ i, |z i|≤R
  rounds : ∀ x∈S, |x-z (t x)|≤δ

private def emptyNullQuantizer (μ : Measure ℝ) (R δ : ℝ) (hR : 0≤R) :
    PrattNullQuantizer μ R δ ∅ where
  I := Unit
  finite := inferInstance
  t := fun _=>()
  z := fun _=>0
  measurableFibers i := by cases i; simp
  nullFibers i := by cases i; simp
  span _ := by simpa only [abs_zero] using hR
  rounds := fun x h=> h.elim

private def PrattNullQuantizer.restrict {μ : Measure ℝ} {R δ : ℝ} {S T : Set ℝ}
    (Q : PrattNullQuantizer μ R δ S) (h : T⊆S) : PrattNullQuantizer μ R δ T where
  I := Q.I
  finite := Q.finite
  t := Q.t
  z := Q.z
  measurableFibers := Q.measurableFibers
  nullFibers := Q.nullFibers
  span := Q.span
  rounds x hx := Q.rounds x (h hx)

private def PrattNullQuantizer.addBall {μ : Measure ℝ} {R δ : ℝ} {S : Set ℝ}
    (Q : PrattNullQuantizer μ R δ S) (c r : ℝ)
    (hc : |c|≤R) (hr : r≤δ) (N : μ (frontier (Metric.ball c r))=0) :
    PrattNullQuantizer μ R δ (Metric.ball c r ∪ S) := by
  letI : Fintype Q.I := Q.finite
  let U := Metric.ball c r
  let t (x : ℝ) : Option Q.I := if x∈U then none else some (Q.t x)
  let z : Option Q.I→ℝ := fun i=>i.elim c Q.z
  have En : t ⁻¹' {none}=U := by ext x; by_cases H : x∈U <;> simp [t,H]
  have Es (i : Q.I) : t ⁻¹' {some i}=Uᶜ∩(Q.t ⁻¹' {i}) := by
    ext x
    by_cases H : x∈U <;> simp [t,H]
  refine ⟨Option Q.I,inferInstance,t,z,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => rw [En]; exact Metric.isOpen_ball.measurableSet
    | some i => rw [Es]; exact Metric.isOpen_ball.measurableSet.compl.inter (Q.measurableFibers i)
  · intro i
    cases i with
    | none => rw [En]; exact N
    | some i =>
      rw [Es]
      apply le_antisymm _ (zero_le _)
      calc
        _ ≤ μ (frontier Uᶜ ∪ frontier (Q.t ⁻¹' {i}))  := measure_mono (fun x hx=>
          (frontier_inter_subset _ _ hx).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.2))
        _ ≤ μ (frontier Uᶜ)+μ (frontier (Q.t ⁻¹' {i})) := measure_union_le _ _
        _ = 0 := by rw [frontier_compl,N,Q.nullFibers i,zero_add]
  · intro i
    cases i with
    | none => exact hc
    | some i => exact Q.span i
  · intro x hx
    by_cases H : x∈U
    · have hdist : |x-c|<r := by simpa only [U,Metric.mem_ball,Real.dist_eq] using H
      simpa only [t,if_pos H,z,Option.elim] using hdist.le.trans hr
    · have hS : x∈S := (show x∈U ∨ x∈S from hx).resolve_left H
      simpa only [t,if_neg H,z,Option.elim] using Q.rounds x hS

/-- A finite continuity-set quantizer always exists on a compact
real interval, with arbitrarily small prescribed rounding error. -/
theorem pratt_null_quantizer_exists (ν : ProbabilityMeasure ℝ) (R δ : ℝ)
    (hR : 0<R) (hδ : 0<δ) :
    Nonempty (PrattNullQuantizer (ν:Measure ℝ) R δ (Icc (-R) R)) := by
  let K := Icc (-R) R
  have E (x : K) : ∃ r ∈ Ioo 0 δ, (ν:Measure ℝ) (frontier (Metric.ball (x:ℝ) r))=0 := by
    simpa only [Metric.thickening_singleton] using
      exists_null_frontier_thickening (ν:Measure ℝ) ({(x:ℝ)}:Set ℝ) hδ
  choose r Er Nr using E
  let U (x : K) := Metric.ball (x:ℝ) (r x)
  have Cover : K⊆⋃ i,U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (Er ⟨x,hx⟩).1⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _=>Metric.isOpen_ball) Cover
  have A (F : Finset K) : Nonempty (PrattNullQuantizer (ν:Measure ℝ) R δ (⋃ i∈F,U i)) := by
    induction F using Finset.induction_on with
    | empty => simpa using (show Nonempty (PrattNullQuantizer (ν:Measure ℝ) R δ ∅) from
        ⟨emptyNullQuantizer _ _ _ hR.le⟩)
    | @insert x F hx IH =>
      obtain ⟨Q⟩ := IH
      have Q' := Q.addBall (x:ℝ) (r x) (abs_le.mpr x.property) (Er x).2.le (Nr x)
      simpa [U] using (show Nonempty (PrattNullQuantizer (ν:Measure ℝ) R δ
          (Metric.ball (x:ℝ) (r x) ∪ ⋃ i∈F,U i)) from ⟨Q'⟩)
  obtain ⟨Q⟩ := A F
  exact ⟨Q.restrict hF⟩

end
end Pratt

#print axioms Pratt.pratt_null_quantizer_exists
