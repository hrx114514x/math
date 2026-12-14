import Suite.PrattResumeBinaryW2
import Mathlib.Probability.Kernel.Disintegration.Integral

namespace Pratt
open ProbabilityTheory MeasureTheory Set
open scoped ProbabilityTheory
noncomputable section

private def middleLeft (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1,p.2.1)
private def middleRight (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1,p.2.2)
private def leftMiddle (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.2.1,p.1)
private def leftRight (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.2.1,p.2.2)

private theorem mML : Measurable middleLeft := by
  unfold middleLeft; fun_prop
private theorem mMR : Measurable middleRight := by
  unfold middleRight; fun_prop
private theorem mLM : Measurable leftMiddle := by
  unfold leftMiddle; fun_prop
private theorem mLR : Measurable leftRight := by
  unfold leftRight; fun_prop

private theorem map_compProd_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ η : Kernel ℝ ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ ⊗ₘ (κ×ₖη)).map middleLeft = μ ⊗ₘ κ := by
  ext T hT
  rw [Measure.map_apply mML hT,Measure.compProd_apply (mML hT),Measure.compProd_apply hT]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply]
  let U := Prod.mk x ⁻¹' T
  change ((κ x).prod (η x)) (Prod.fst ⁻¹' U) = κ x U
  have E := Measure.map_apply (μ:=(κ x).prod (η x)) measurable_fst (measurable_prodMk_left (x:=x) hT)
  rw [Measure.map_fst_prod,measure_univ,one_smul] at E
  exact E.symm

private theorem map_compProd_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ η : Kernel ℝ ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ ⊗ₘ (κ×ₖη)).map middleRight = μ ⊗ₘ η := by
  ext T hT
  rw [Measure.map_apply mMR hT,Measure.compProd_apply (mMR hT),Measure.compProd_apply hT]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply]
  let U := Prod.mk x ⁻¹' T
  change ((κ x).prod (η x)) (Prod.snd ⁻¹' U) = η x U
  have E := Measure.map_apply (μ:=(κ x).prod (η x)) measurable_snd (measurable_prodMk_left (x:=x) hT)
  rw [Measure.map_snd_prod,measure_univ,one_smul] at E
  exact E.symm

/-- Two given couplings sharing their middle marginal can be glued
by conditional kernels. This uses no choice of optimal coupling. -/
theorem pratt_glue_real_couplings (P Q : Measure (ℝ×ℝ)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (H : P.map Prod.snd=Q.map Prod.fst) :
    ∃ J : Measure (ℝ×ℝ×ℝ), IsProbabilityMeasure J ∧
      J.map leftMiddle=P ∧ J.map middleRight=Q := by
  let V := P.map Prod.swap
  let B := Q.map Prod.fst
  letI : IsProbabilityMeasure V := isProbabilityMeasure_map measurable_swap.aemeasurable
  letI : IsProbabilityMeasure B := isProbabilityMeasure_map measurable_fst.aemeasurable
  let J : Measure (ℝ×ℝ×ℝ) := B ⊗ₘ (V.condKernel×ₖQ.condKernel)
  have hV : V.fst=B := by rw [show V=P.map Prod.swap from rfl, Measure.fst_map_swap]; exact H
  have hQ : Q.fst=B := rfl
  have eV : J.map middleLeft=V := by
    rw [show J=B⊗ₘ(V.condKernel×ₖQ.condKernel) from rfl,map_compProd_left,←hV]
    exact V.disintegrate V.condKernel
  have eQ : J.map middleRight=Q := by
    rw [show J=B⊗ₘ(V.condKernel×ₖQ.condKernel) from rfl,map_compProd_right,←hQ]
    exact Q.disintegrate Q.condKernel
  refine ⟨J,⟨by change (B⊗ₘ(V.condKernel×ₖQ.condKernel)) univ=1; simp⟩,?_,eQ⟩
  calc
    J.map leftMiddle=(J.map middleLeft).map Prod.swap := by
      rw [Measure.map_map measurable_swap mML]; rfl
    _ = P := by rw [eV]; change (P.map Prod.swap).map Prod.swap=P
                rw [Measure.map_map measurable_swap measurable_swap]
                simp

private def glueCost (p : ℝ×ℝ) := (p.1-p.2)^2
private theorem glueCost_meas {m : Measure (ℝ×ℝ)} : AEStronglyMeasurable glueCost m := by
  unfold glueCost
  exact ((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable

private theorem gluing_cost_mem (A B C : Measure ℝ)
    {r s : ℝ} (R : r∈prattQuadraticCouplingCosts A B)
    (S : s∈prattQuadraticCouplingCosts B C) :
    ∃ z∈prattQuadraticCouplingCosts A C,z≤2*(r+s) := by
  obtain ⟨P,hP,pA,pB,IP,R⟩ := R
  obtain ⟨Q,hQ,qB,qC,IQ,S⟩ := S
  letI := hP
  letI := hQ
  obtain ⟨J,hJ,jP,jQ⟩ := pratt_glue_real_couplings P Q (pB.trans qB.symm)
  letI := hJ
  let U := J.map leftRight
  have uA : U.map Prod.fst=A := by
    calc
      _ = (J.map leftMiddle).map Prod.fst := by
        change (J.map leftRight).map Prod.fst=(J.map leftMiddle).map Prod.fst
        rw [Measure.map_map measurable_fst mLR,Measure.map_map measurable_fst mLM]; rfl
      _ = _ := by rwa [jP]
  have uC : U.map Prod.snd=C := by
    calc
      _ = (J.map middleRight).map Prod.snd := by
        change (J.map leftRight).map Prod.snd=(J.map middleRight).map Prod.snd
        rw [Measure.map_map measurable_snd mLR,Measure.map_map measurable_snd mMR]; rfl
      _ = _ := by rwa [jQ]
  have iP : Integrable (glueCost ∘ leftMiddle) J :=
    (integrable_map_measure glueCost_meas mLM.aemeasurable).1 (jP.symm ▸ IP)
  have iQ : Integrable (glueCost ∘ middleRight) J :=
    (integrable_map_measure glueCost_meas mMR.aemeasurable).1 (jQ.symm ▸ IQ)
  have N (p : ℝ×ℝ×ℝ) : glueCost (leftRight p)≤2*(glueCost (leftMiddle p)+glueCost (middleRight p)) := by
    unfold glueCost leftRight leftMiddle middleRight
    nlinarith only [sq_nonneg (p.2.1-p.1-(p.1-p.2.2))]
  have iU : Integrable (glueCost ∘ leftRight) J :=
    ((iP.add iQ).const_mul 2).mono'
      ((((continuous_fst.sub continuous_snd).pow 2).measurable.comp mLR).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun p => by
        have h : 0≤glueCost (leftRight p) := sq_nonneg _
        rw [Real.norm_eq_abs]
        change |glueCost (leftRight p)| ≤ _
        rw [abs_of_nonneg h]
        exact N p))
  have I : Integrable glueCost U := (integrable_map_measure glueCost_meas mLR.aemeasurable).2 iU
  refine ⟨prattCouplingCost U,⟨U,isProbabilityMeasure_map mLR.aemeasurable,uA,uC,I,rfl⟩,?_⟩
  rw [R,S]
  change (∫ x,glueCost x ∂U) ≤ 2*((∫ x,glueCost x ∂P)+(∫ x,glueCost x ∂Q))
  rw [show U=J.map leftRight from rfl,integral_map mLR.aemeasurable glueCost_meas,←jP,←jQ,
    integral_map mLM.aemeasurable glueCost_meas,integral_map mMR.aemeasurable glueCost_meas]
  change (∫ p,(glueCost ∘ leftRight) p ∂J) ≤
    2*((∫ p,(glueCost ∘ leftMiddle) p ∂J)+(∫ p,(glueCost ∘ middleRight) p ∂J))
  rw [←integral_add iP iQ,←integral_const_mul]
  exact integral_mono iU ((iP.add iQ).const_mul 2) N

/-- Any two real probability laws with quadratic moments have an
admissible coupling, without a centering premise. -/
theorem pratt_quadratic_cost_exists (A B : Measure ℝ) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] (ha : Integrable (fun x : ℝ=>x^2) A)
    (hb : Integrable (fun x : ℝ=>x^2) B) :
    (prattQuadraticCouplingCosts A B).Nonempty := by
  let P := A.prod B
  have pA : P.map Prod.fst=A := by simp [P]
  have pB : P.map Prod.snd=B := by simp [P]
  have M {m : Measure ℝ} : AEStronglyMeasurable (fun x : ℝ=>x^2) m :=
    (continuous_id.pow 2).aestronglyMeasurable
  have ip : Integrable (fun p : ℝ×ℝ=>p.1^2) P :=
    (integrable_map_measure M measurable_fst.aemeasurable).1 (pA.symm ▸ ha)
  have iq : Integrable (fun p : ℝ×ℝ=>p.2^2) P :=
    (integrable_map_measure M measurable_snd.aemeasurable).1 (pB.symm ▸ hb)
  refine ⟨prattCouplingCost P,⟨P,inferInstance,pA,pB,?_,rfl⟩⟩
  refine ((ip.add iq).const_mul 2).mono' glueCost_meas (Filter.Eventually.of_forall fun p=>?_ )
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (p.1-p.2))]
  change (p.1-p.2)^2≤2*(p.1^2+p.2^2)
  nlinarith only [sq_nonneg (p.1+p.2)]

/-- Squared quadratic Wasserstein distance obeys the coarse triangle
inequality, sufficient for transfer of convergence. -/
theorem pratt_squared_W₂_le_two_add (A B C : Measure ℝ)
    (P : (prattQuadraticCouplingCosts A B).Nonempty)
    (Q : (prattQuadraticCouplingCosts B C).Nonempty) :
    prattSquaredW₂ A C ≤ 2*(prattSquaredW₂ A B+prattSquaredW₂ B C) := by
  unfold prattSquaredW₂
  have h (r : ℝ) (hr : r∈prattQuadraticCouplingCosts A B) :
      sInf (prattQuadraticCouplingCosts A C)/2-r≤sInf (prattQuadraticCouplingCosts B C) := by
    apply le_csInf Q
    intro t ht
    obtain ⟨z,hz,le⟩ := gluing_cost_mem A B C hr ht
    have H := csInf_le (pratt_costs_bddBelow A C) hz
    linarith
  have e : sInf (prattQuadraticCouplingCosts A C)/2-sInf (prattQuadraticCouplingCosts B C)≤
      sInf (prattQuadraticCouplingCosts A B) := by
    apply le_csInf P
    intro r hr
    linarith [h r hr]
  linarith

end
end Pratt

#print axioms Pratt.pratt_glue_real_couplings
#print axioms Pratt.pratt_squared_W₂_le_two_add
