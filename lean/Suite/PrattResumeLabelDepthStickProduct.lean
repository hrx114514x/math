import Suite.PrattResumeLabelWalkProduct
namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelStickResidual (U : ℕ→ℝ) (n : ℕ) : ℝ := ∏ j∈Finset.range n,(1-U j)

def prattLabelStickWeight (U : ℕ→ℝ) (n : ℕ) : ℝ := U n*prattLabelStickResidual U n

theorem pratt_label_stick_residual_succ (U : ℕ→ℝ) (n : ℕ) :
    prattLabelStickResidual U (n+1)=prattLabelStickResidual U n*(1-U n) := by
  unfold prattLabelStickResidual
  rw [Finset.prod_range_succ]

theorem pratt_label_stick_telescopes (U : ℕ→ℝ) (n : ℕ) :
    (∑ j∈Finset.range n,prattLabelStickWeight U j)+prattLabelStickResidual U n=1 := by
  induction n with
  | zero => simp [prattLabelStickResidual]
  | succ n ih =>
    rw [Finset.sum_range_succ,pratt_label_stick_residual_succ]
    unfold prattLabelStickWeight at *
    linarith only [ih,show U n*prattLabelStickResidual U n+
      prattLabelStickResidual U n*(1-U n)=prattLabelStickResidual U n by ring]

theorem pratt_label_stick_finite_mass (U : ℕ→ℝ) (hU : ∀ j,U j∈Ioo (0:ℝ) 1) (n : ℕ) :
    0<prattLabelStickResidual U n ∧ (0<prattLabelStickWeight U n ∧ prattLabelStickWeight U n<1) ∧
    (∑ j∈Finset.range n,prattLabelStickWeight U j)<1 := by
  have hR (n : ℕ) : 0<prattLabelStickResidual U n :=
    Finset.prod_pos (fun j _=>sub_pos.mpr (hU j).2)
  have hR' : prattLabelStickResidual U n≤1 :=
    Finset.prod_le_one (fun j _=>(sub_pos.mpr (hU j).2).le)
      (fun j _=>sub_le_self _ (hU j).1.le)
  exact ⟨hR n,⟨mul_pos (hU n).1 (hR n),
    (mul_le_mul_of_nonneg_left hR' (hU n).1.le).trans_lt (by simpa only [mul_one] using (hU n).2)⟩,
    by linarith only [pratt_label_stick_telescopes U n,hR n]⟩

theorem pratt_label_stick_residual_measurable (n : ℕ) :
    Measurable (fun U : ℕ→ℝ=>prattLabelStickResidual U n) := by
  unfold prattLabelStickResidual
  exact Finset.measurable_prod _ (fun j _=>measurable_const.sub (measurable_pi_apply j))

theorem pratt_label_stick_weight_measurable (n : ℕ) :
    Measurable (fun U : ℕ→ℝ=>prattLabelStickWeight U n) :=
  (measurable_pi_apply n).mul (pratt_label_stick_residual_measurable n)

theorem pratt_label_stick_uniform_independent :
    iIndepFun (fun n : ℕ=>fun U : ℕ→ℝ=>U n) prattWalkUniformProduct := by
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

#print axioms pratt_label_stick_telescopes
#print axioms pratt_label_stick_finite_mass
#print axioms pratt_label_stick_uniform_independent
end
end Pratt
