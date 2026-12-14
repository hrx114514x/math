import Suite.PrattResumeLabelWalkCylinder
import Suite.PrattResumeLabelUnitUniformQuantileLaw
import Suite.PrattResumeLabelPathTelescope
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic

namespace Pratt
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2300000

def prattWalkUniformProduct : Measure (ℕ→ℝ) :=
  Measure.infinitePi (fun _ : ℕ=>prattUnitUniform)

instance : IsProbabilityMeasure prattWalkUniformProduct := by
  unfold prattWalkUniformProduct
  infer_instance

theorem pratt_walk_uniform_product_eval (n : ℕ) :
    prattWalkUniformProduct.map (fun U : ℕ→ℝ=>U n)=prattUnitUniform := by
  ext E hE
  rw [Measure.map_apply (measurable_pi_apply n) hE]
  have HE : (fun U : ℕ→ℝ=>U n) ⁻¹' E =
      Set.pi (↑({n} : Finset ℕ) : Set ℕ) (fun _=>E) := by
    ext U
    simp [Set.mem_pi]
  rw [HE,prattWalkUniformProduct,Measure.infinitePi_pi (fun _ : ℕ=>prattUnitUniform) (s:={n}) (t:=fun _=>E) (fun _ _=>hE),Finset.prod_singleton]

theorem pratt_walk_uniform_ae :
    ∀ᵐ U ∂prattWalkUniformProduct, ∀ n : ℕ,U n∈Ioo (0:ℝ) 1 := by
  apply eventually_countable_forall.mpr
  intro n
  have H : ∀ᵐ u ∂prattUnitUniform, u∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  rw [←pratt_walk_uniform_product_eval n] at H
  exact (ae_map_iff (measurable_pi_apply n).aemeasurable measurableSet_Ioo).mp H

def prattWalkExponential (n : ℕ) (U : ℕ→ℝ) : ℝ := -Real.log (1-U n)

theorem pratt_walk_exponential_measurable (n : ℕ) : Measurable (prattWalkExponential n) :=
  (Real.measurable_log.comp (measurable_const.sub (measurable_pi_apply n))).neg

theorem pratt_walk_exponential_independent :
    iIndepFun prattWalkExponential prattWalkUniformProduct := by
  have hU : iIndepFun (fun n : ℕ=>fun U : ℕ→ℝ=>U n) prattWalkUniformProduct := by
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S E hE
    have hSet : (⋂ i∈S,(fun U : ℕ→ℝ=>U i) ⁻¹' E i)=Set.pi (↑S : Set ℕ) E := by
      ext U
      simp [Set.mem_pi]
    rw [hSet,prattWalkUniformProduct,Measure.infinitePi_pi (fun _ : ℕ=>prattUnitUniform) hE]
    apply Finset.prod_congr rfl
    intro i hi
    calc
      _ = (prattWalkUniformProduct.map (fun U : ℕ→ℝ=>U i)) (E i) :=
        congrArg (fun m : Measure ℝ=>m (E i)) (pratt_walk_uniform_product_eval i).symm
      _ = _ := Measure.map_apply (measurable_pi_apply i) (hE i hi)
  exact hU.comp (fun _ u=>-Real.log (1-u)) (fun _=>(Real.measurable_log.comp
    (measurable_const.sub measurable_id)).neg)

theorem pratt_walk_exponential_tail (n : ℕ) (t : ℝ) (ht : 0≤t) :
    prattWalkUniformProduct {U : ℕ→ℝ | t<prattWalkExponential n U}=
      ENNReal.ofReal (Real.exp (-t)) := by
  let E := {u : ℝ | t < -Real.log (1-u)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Real.measurable_log.comp
    (measurable_const.sub measurable_id)).neg
  have H := pratt_unit_uniform_exponential_tail t ht
  rw [←pratt_walk_uniform_product_eval n,Measure.map_apply (measurable_pi_apply n) hE] at H
  exact H

theorem pratt_walk_cells_probability (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (q : ℕ) (hq : q.Prime) (w : List ℕ) (hw : prattLabelUpWord q w) :
    (∏ i∈Finset.range w.length,prattUnitUniform (prattWalkCell c q w i))=
      ENNReal.ofReal (prattLabelUpWordProbability c q w) := by
  induction w generalizing q with
  | nil => simp [prattLabelUpWordProbability]
  | cons r w ih =>
    obtain ⟨hqr,hr,hW⟩:=hw
    rw [List.length_cons,Finset.prod_range_succ']
    simp only [prattWalkCell]
    rw [ih r hr hW]
    have HE : {u : ℝ | prattWalkNext c q u=r}=
        {u : ℝ | prattUniformQuantile (prattLabelUpwardKernel c q) u=r} := by
      ext u
      simp [prattWalkNext,hq,prattLabelMarkovQuantile]
    rw [HE,pratt_unit_uniform_atom _ (h₀ q hq) (hS q hq),mul_comm,
      ←ENNReal.ofReal_mul (h₀ q hq r)]
    rfl

theorem pratt_walk_valid_cylinder_probability (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (q : ℕ) (hq : q.Prime) (w : List ℕ) (hw : prattLabelUpWord q w) :
    prattWalkUniformProduct {U : ℕ→ℝ | prattWalkWord c w.length q U=w} =
      ENNReal.ofReal (prattLabelUpWordProbability c q w) := by
  rw [pratt_walk_prefix_cylinder,prattWalkUniformProduct,Measure.infinitePi_pi]
  · exact pratt_walk_cells_probability c h₀ hS q hq w hw
  · exact fun j _=>pratt_walk_cell_measurable c h₀ hS q w j

theorem pratt_walk_next_coordinate_on_prefix (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (q : ℕ) (hq : q.Prime) (w : List ℕ) (hw : prattLabelUpWord q w) :
    (prattWalkUniformProduct.restrict {U : ℕ→ℝ | prattWalkWord c w.length q U=w}).map
      (fun U : ℕ→ℝ=>U w.length)=
      ENNReal.ofReal (prattLabelUpWordProbability c q w) • prattUnitUniform := by
  ext E hE
  have hP : MeasurableSet ((fun U : ℕ→ℝ=>U w.length) ⁻¹' E) := (measurable_pi_apply w.length) hE
  rw [Measure.map_apply (measurable_pi_apply w.length) hE,
    Measure.restrict_apply hP,Measure.smul_apply]
  rw [inter_comm]
  change prattWalkUniformProduct {U : ℕ→ℝ | prattWalkWord c w.length q U=w ∧ U w.length∈E}=_
  rw [pratt_walk_prefix_next_cylinder,prattWalkUniformProduct,Measure.infinitePi_pi,
    Finset.prod_range_succ,if_pos rfl]
  · have H : (∏ i∈Finset.range w.length,prattUnitUniform
        (if i=w.length then E else prattWalkCell c q w i)) =
          ∏ i∈Finset.range w.length,prattUnitUniform (prattWalkCell c q w i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (ne_of_lt (Finset.mem_range.mp hi))]
    rw [H,pratt_walk_cells_probability c h₀ hS q hq w hw]
    rfl
  · intro i _
    split <;> first | exact hE | exact pratt_walk_cell_measurable c h₀ hS q w i

#print axioms pratt_walk_exponential_independent
#print axioms pratt_walk_exponential_tail
#print axioms pratt_walk_valid_cylinder_probability
#print axioms pratt_walk_next_coordinate_on_prefix
end
end Pratt
