import Suite.PrattResumeGEMExactWeightedSquare
namespace Pratt
open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1300000

def prattGEMJointProduct (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    Measure ((ℕ→ℝ)×(ℕ→ℝ×ℝ)) :=
  prattWalkUniformProduct.prod (Measure.infinitePi (fun _ : ℕ=>η))

instance (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (prattGEMJointProduct η) := by
  unfold prattGEMJointProduct
  infer_instance

def prattGEMJointRead (f : ℝ×ℝ→ℝ) (x : (ℕ→ℝ)×(ℕ→ℝ×ℝ)) :
    (ℕ→ℝ)×(ℕ→ℝ) := (x.1, fun n=>f (x.2 n))

theorem prattGEMJointRead_measurable {f : ℝ×ℝ→ℝ} (hf : Measurable f) :
    Measurable (prattGEMJointRead f) :=
  measurable_id.prodMap (measurable_pi_lambda _ fun n=>hf.comp (measurable_pi_apply n))

theorem prattGEMJointRead_preserving (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η]
    (f : ℝ×ℝ→ℝ) (hf : Measurable f) :
    MeasurePreserving (prattGEMJointRead f) (prattGEMJointProduct η)
      (letI : IsProbabilityMeasure (η.map f) := isProbabilityMeasure_map hf.aemeasurable
       prattGEMMarkedProduct (η.map f)) := by
  refine ⟨prattGEMJointRead_measurable hf,?_⟩
  change (prattGEMJointProduct η).map (Prod.map id (fun (x : ℕ→ℝ×ℝ) n=>f (x n)))=_
  unfold prattGEMJointProduct
  have hfun : Measurable (fun (x : ℕ→ℝ×ℝ) n=>f (x n)) :=
    measurable_pi_lambda _ fun n=>hf.comp (measurable_pi_apply n)
  rw [←Measure.map_prod_map _ _ measurable_id hfun,
    Measure.map_id,pratt_infinitePi_map_coordinate η f hf]
  rfl

def prattGEMLawStep (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure ℝ :=
  (prattGEMMarkedProduct ν).map prattGEMValue

theorem prattGEMLawStep_eq_of_eq (m n : Measure ℝ) [IsProbabilityMeasure m]
    [IsProbabilityMeasure n] (h : m=n) : prattGEMLawStep m=prattGEMLawStep n := by
  subst n
  rfl

def prattGEMPairEval (x : (ℕ→ℝ)×(ℕ→ℝ×ℝ)) : ℝ×ℝ :=
  (prattGEMValue (prattGEMJointRead Prod.fst x),prattGEMValue (prattGEMJointRead Prod.snd x))

theorem prattGEMPairEval_measurable : Measurable prattGEMPairEval :=
  (prattGEMValue_measurable.comp (prattGEMJointRead_measurable measurable_fst)).prodMk
    (prattGEMValue_measurable.comp (prattGEMJointRead_measurable measurable_snd))

def prattGEMCoupleStep (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] : Measure (ℝ×ℝ) :=
  (prattGEMJointProduct η).map prattGEMPairEval

instance (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (prattGEMCoupleStep η) :=
  isProbabilityMeasure_map prattGEMPairEval_measurable.aemeasurable

theorem pratt_gem_couple_first (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    (prattGEMCoupleStep η).map Prod.fst=
      (letI : IsProbabilityMeasure (η.map Prod.fst) := isProbabilityMeasure_map measurable_fst.aemeasurable
       prattGEMLawStep (η.map Prod.fst)) := by
  unfold prattGEMCoupleStep
  rw [Measure.map_map measurable_fst prattGEMPairEval_measurable]
  change (prattGEMJointProduct η).map (prattGEMValue ∘ prattGEMJointRead Prod.fst)=_
  rw [←Measure.map_map prattGEMValue_measurable (prattGEMJointRead_measurable measurable_fst),
    (prattGEMJointRead_preserving η Prod.fst measurable_fst).map_eq]
  rfl

theorem pratt_gem_couple_second (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    (prattGEMCoupleStep η).map Prod.snd=
      (letI : IsProbabilityMeasure (η.map Prod.snd) := isProbabilityMeasure_map measurable_snd.aemeasurable
       prattGEMLawStep (η.map Prod.snd)) := by
  unfold prattGEMCoupleStep
  rw [Measure.map_map measurable_snd prattGEMPairEval_measurable]
  change (prattGEMJointProduct η).map (prattGEMValue ∘ prattGEMJointRead Prod.snd)=_
  rw [←Measure.map_map prattGEMValue_measurable (prattGEMJointRead_measurable measurable_snd),
    (prattGEMJointRead_preserving η Prod.snd measurable_snd).map_eq]
  rfl

theorem pratt_gem_coupled_step_cost_exact (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η]
    (h1 : PrattCenteredLaw (η.map Prod.fst)) (h2 : PrattCenteredLaw (η.map Prod.snd)) :
    Integrable (fun x=>(x.1-x.2)^2) (prattGEMCoupleStep η) ∧
      prattCouplingCost (prattGEMCoupleStep η)=(1/2)*prattCouplingCost η := by
  let D (x : ℝ×ℝ) := x.1-x.2
  have dM : Measurable D := measurable_fst.sub measurable_snd
  letI : IsProbabilityMeasure (η.map D) := isProbabilityMeasure_map dM.aemeasurable
  letI : IsProbabilityMeasure (η.map Prod.fst) := isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure (η.map Prod.snd) := isProbabilityMeasure_map measurable_snd.aemeasurable
  obtain ⟨dI,dQ,dc⟩ := pratt_centered_coupling_integrable η h1 h2
  have dC : PrattCenteredLaw (η.map D) := ⟨
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable dM.aemeasurable).2 dI,
    (integrable_map_measure (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable dM.aemeasurable).2 dQ,
    (integral_map dM.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).trans dc⟩
  have a1 := (prattGEMJointRead_preserving η Prod.fst measurable_fst).quasiMeasurePreserving.ae
    (pratt_gem_weighted_marks_abs_summable (η.map Prod.fst) h1.1)
  have a2 := (prattGEMJointRead_preserving η Prod.snd measurable_snd).quasiMeasurePreserving.ae
    (pratt_gem_weighted_marks_abs_summable (η.map Prod.snd) h2.1)
  let Q (y : (ℕ→ℝ)×(ℕ→ℝ)) := (∑' n,prattLabelStickWeight y.1 n*y.2 n)^2
  have qM : Measurable Q := (pratt_measurable_real_tsum _ fun n=>
    ((pratt_label_stick_weight_measurable n).comp measurable_fst).mul
      ((measurable_pi_apply n).comp measurable_snd)).pow_const 2
  have e : (fun x=>((prattGEMPairEval x).1-(prattGEMPairEval x).2)^2) =ᵐ[prattGEMJointProduct η]
      Q ∘ prattGEMJointRead D := by
    filter_upwards [a1,a2] with x hu hv
    change (prattGEMValue (prattGEMJointRead Prod.fst x)-
      prattGEMValue (prattGEMJointRead Prod.snd x))^2 = _
    congr 1
    unfold prattGEMValue prattGEMJointRead
    change (_ + (∑' n,prattLabelStickWeight x.1 n*(x.2 n).1))-
      (_ + (∑' n,prattLabelStickWeight x.1 n*(x.2 n).2)) = ∑' n,prattLabelStickWeight x.1 n*D (x.2 n)
    rw [show ∀ a b c : ℝ,(a+b)-(a+c)=b-c by intros; ring]
    change Summable (fun n=>‖prattLabelStickWeight x.1 n*(x.2 n).1‖) at hu
    change Summable (fun n=>‖prattLabelStickWeight x.1 n*(x.2 n).2‖) at hv
    rw [←hu.of_norm.tsum_sub hv.of_norm]
    simp_rw [D,mul_sub]
  have sq := pratt_gem_iid_weighted_sq_exact (η.map D) dC
  refine ⟨?_,?_⟩
  · apply (integrable_map_measure ((measurable_fst.sub measurable_snd).pow_const 2).aestronglyMeasurable
      prattGEMPairEval_measurable.aemeasurable).2
    exact (pratt_integrable_preserving_comp (prattGEMJointRead_preserving η D dM)
      sq.1).congr e.symm
  unfold prattCouplingCost prattGEMCoupleStep
  rw [integral_map prattGEMPairEval_measurable.aemeasurable
    ((measurable_fst.sub measurable_snd).pow_const 2).aestronglyMeasurable,integral_congr_ae e]
  change (∫ a,Q (prattGEMJointRead D a) ∂prattGEMJointProduct η)=_
  calc
    _ = (∫ y,Q y ∂prattGEMMarkedProduct (η.map D)) :=
      pratt_integral_preserving_comp (prattGEMJointRead_preserving η D dM) qM.aestronglyMeasurable
    _ = _ := sq.2.trans (congrArg (fun r : ℝ=>(1/2)*r)
      (integral_map dM.aemeasurable (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable))

#print axioms pratt_gem_coupled_step_cost_exact
end
end Pratt
