import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Suite.PrattResumeLabelWalkProduct
import Mathlib.MeasureTheory.Integral.Prod
import Suite.PrattResumeLabelDepthStickProduct
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical Interval
noncomputable section
set_option maxHeartbeats 1800000

/-- Iterated uniform innovations, preserving the evolving residual length. -/
def prattLabelUniformInnovationIntegral : ℕ→ℝ→(List ℝ→ℝ)→ℝ
  | 0,_,f => f []
  | n+1,r,f => ∫ u in (0:ℝ)..1,
      prattLabelUniformInnovationIntegral n (r*(1-u)) (fun v=>f ((r*u)::v))

/-- True triangular simplex density as successive Lebesgue integrals:
the reciprocal current residual appears at each coordinate. -/
def prattLabelSimplexDensityIntegral : ℕ→ℝ→(List ℝ→ℝ)→ℝ
  | 0,_,f => f []
  | n+1,r,f => r⁻¹*(∫ x in (0:ℝ)..r,
      prattLabelSimplexDensityIntegral n (r-x) (fun v=>f (x::v)))

/-- The exact finite-k Jacobian, proved by one-dimensional rescaling at
each residual, not a declared volume or independence premise. -/
theorem pratt_label_stick_simplex_density (n : ℕ) (r : ℝ) (hr : 0<r) (f : List ℝ→ℝ) :
    prattLabelUniformInnovationIntegral n r f=prattLabelSimplexDensityIntegral n r f := by
  induction n generalizing r f with
  | zero => rfl
  | succ n ih =>
    simp only [prattLabelUniformInnovationIntegral,prattLabelSimplexDensityIntegral]
    have hA : (∫ u in (0:ℝ)..1,
      prattLabelUniformInnovationIntegral n (r*(1-u)) (fun v=>f ((r*u)::v)))=
      ∫ u in (0:ℝ)..1,
        prattLabelSimplexDensityIntegral n (r-r*u) (fun v=>f ((r*u)::v)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
        ←MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [ih _ (mul_pos hr (sub_pos.mpr hu.2)),show r*(1-u)=r-r*u by ring]
    rw [hA]
    simpa only [mul_zero,mul_one,smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left
        (f:=fun x=>prattLabelSimplexDensityIntegral n (r-x) (fun v=>f (x::v))) (a:=0) (b:=1) hr.ne')

theorem pratt_label_stick_simplex_density_normalizes (n : ℕ) (r : ℝ) (hr : 0<r) :
    prattLabelSimplexDensityIntegral n r (fun _=>1)=1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [prattLabelSimplexDensityIntegral]
    have hA : (∫ x in (0:ℝ)..r,
        prattLabelSimplexDensityIntegral n (r-x) (fun _=>1))=r := by
      calc
        _ = ∫ x in (0:ℝ)..r,(1:ℝ) := by
            rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le,
              ←MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
            apply setIntegral_congr_fun measurableSet_Ioo
            intro x hx
            exact ih _ (sub_pos.mpr hx.2)
        _ = _ := by simp [intervalIntegral.integral_const]
    rw [hA,inv_mul_cancel₀ hr.ne']

#print axioms pratt_label_stick_simplex_density
#print axioms pratt_label_stick_simplex_density_normalizes
end
end Pratt
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical
noncomputable section

def prattUniformPrefix (n : ℕ) (U : ℕ → ℝ) : Fin n → ℝ := fun i => U i.val

theorem pratt_uniform_prefix_measurable (n : ℕ) : Measurable (prattUniformPrefix n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem pratt_uniform_prefix_actual_product (n : ℕ) :
    prattWalkUniformProduct.map (prattUniformPrefix n) =
      Measure.pi (fun _ : Fin n => prattUnitUniform) := by
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply (pratt_uniform_prefix_measurable n) (MeasurableSet.univ_pi hS)]
  let t : ℕ → Set ℝ := fun i => if h : i<n then S ⟨i,h⟩ else Set.univ
  have hT (i : ℕ) (hi : i ∈ Finset.range n) : MeasurableSet (t i) := by
    simpa [t,Finset.mem_range.mp hi] using hS ⟨i,Finset.mem_range.mp hi⟩
  have E : (prattUniformPrefix n) ⁻¹' (Set.pi Set.univ S) =
      Set.pi (↑(Finset.range n) : Set ℕ) t := by
    ext U
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro H i hi
      simpa [t,Finset.mem_range.mp hi,prattUniformPrefix] using H ⟨i,Finset.mem_range.mp hi⟩
    · intro H i
      simpa [t,i.isLt,prattUniformPrefix] using H i.val (Finset.mem_range.mpr i.isLt)
  rw [E,prattWalkUniformProduct,Measure.infinitePi_pi _ hT]
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp [t,i.isLt]

end
end Pratt
#print axioms Pratt.pratt_uniform_prefix_actual_product
namespace Pratt
open MeasureTheory Set
open scoped Classical Interval BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattUniformIterated : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0,F => F (fun i => Fin.elim0 i)
  | n+1,F => ∫ u in (0:ℝ)..1, prattUniformIterated n (fun v => F (Fin.cons u v))

theorem pratt_uniform_finite_product_iterated (n : ℕ) (F : (Fin n → ℝ) → ℝ)
    (hF : Integrable F (Measure.pi (fun _ : Fin n => prattUnitUniform))) :
    (∫ v, F v ∂(Measure.pi (fun _ : Fin n => prattUnitUniform))) = prattUniformIterated n F := by
  induction n with
  | zero =>
    have e : ∀ v : Fin 0 → ℝ, v = (fun i => Fin.elim0 i) := fun v => funext fun i => Fin.elim0 i
    simp only [prattUniformIterated]
    simp_rw [e]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => prattUnitUniform) (0 : Fin (n+1))).symm e
    have eqE (u : ℝ) (v : Fin n → ℝ) : e.symm (u,v) = Fin.cons u v := by
      simp [e, Fin.insertNth_zero',Fin.consEquiv]
    have hG : Integrable (fun z : ℝ × (Fin n → ℝ) => F (Fin.cons z.1 z.2))
        (prattUnitUniform.prod (Measure.pi (fun _ : Fin n => prattUnitUniform))) := by
      have H := (hE.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
      apply H.congr
      filter_upwards with z
      exact congrArg F (eqE z.1 z.2)
    have E : (∫ z, F (Fin.cons z.1 z.2) ∂(prattUnitUniform.prod
        (Measure.pi (fun _ : Fin n => prattUnitUniform)))) =
        ∫ v, F v ∂(Measure.pi (fun _ : Fin (n+1) => prattUnitUniform)) := by
      have E' := hE.integral_comp' F
      convert E' using 1
      apply integral_congr_ae
      filter_upwards with z
      exact congrArg F (eqE z.1 z.2).symm
    rw [←E,integral_prod _ hG,prattUniformIterated,
        intervalIntegral.integral_of_le zero_le_one,←restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [hG.prod_right_ae] with u hu
    exact ih _ hu

def prattFiniteStickList : (n : ℕ) → ℝ → (Fin n → ℝ) → List ℝ
  | 0,_,_ => []
  | n+1,r,u => (r*u 0) :: prattFiniteStickList n (r*(1-u 0)) (fun i => u i.succ)

theorem pratt_uniform_iterated_is_actual_innovation (n : ℕ) (r : ℝ) (F : List ℝ → ℝ) :
    prattUniformIterated n (fun u => F (prattFiniteStickList n r u)) =
      prattLabelUniformInnovationIntegral n r F := by
  induction n generalizing r F with
  | zero => rfl
  | succ n ih =>
    simp only [prattUniformIterated,prattLabelUniformInnovationIntegral]
    apply intervalIntegral.integral_congr
    intro u _
    simpa only [prattFiniteStickList,Fin.cons_zero,Fin.cons_succ] using
      ih (r*(1-u)) (fun v => F ((r*u)::v))

theorem pratt_finite_stick_actual_product_jacobian (n : ℕ) (r : ℝ) (hr : 0<r) (F : List ℝ → ℝ)
    (hF : Integrable (fun u => F (prattFiniteStickList n r u))
      (Measure.pi (fun _ : Fin n => prattUnitUniform))) :
    (∫ u, F (prattFiniteStickList n r u) ∂(Measure.pi (fun _ : Fin n => prattUnitUniform))) =
      prattLabelSimplexDensityIntegral n r F := by
  rw [pratt_uniform_finite_product_iterated _ _ hF,pratt_uniform_iterated_is_actual_innovation,
    pratt_label_stick_simplex_density n r hr]

end
end Pratt

#print axioms Pratt.pratt_finite_stick_actual_product_jacobian
namespace Pratt
open MeasureTheory Set
open scoped Classical Interval BigOperators
noncomputable section

theorem pratt_finite_stick_list_matches_actual_prefix (n : ℕ) (r : ℝ) (U : ℕ → ℝ) :
    prattFiniteStickList n r (prattUniformPrefix n U) =
      List.ofFn (fun i : Fin n => r*prattLabelStickWeight U i.val) := by
  induction n generalizing r U with
  | zero => rfl
  | succ n ih =>
    rw [prattFiniteStickList,List.ofFn_succ]
    change r*U 0 ::
        prattFiniteStickList n (r*(1-U 0)) (prattUniformPrefix n (fun i => U (i+1))) =
      (r*prattLabelStickWeight U 0) ::
        List.ofFn (fun i : Fin n => r*prattLabelStickWeight U (i.val+1))
    rw [ih]
    congr 1
    · simp [prattLabelStickWeight,prattLabelStickResidual]
    · congr 1
      funext i
      simp only [prattLabelStickWeight,prattLabelStickResidual,Finset.prod_range_succ']
      ring

theorem pratt_actual_stick_prefix_simplex_jacobian (n : ℕ) (F : List ℝ → ℝ)
    (hF : Integrable (fun u => F (prattFiniteStickList n 1 u))
      (Measure.pi (fun _ : Fin n => prattUnitUniform))) :
    (∫ U, F (List.ofFn (fun i : Fin n => prattLabelStickWeight U i.val)) ∂prattWalkUniformProduct) =
      prattLabelSimplexDensityIntegral n 1 F := by
  have eqP := pratt_uniform_prefix_actual_product n
  have meas : AEStronglyMeasurable (fun u => F (prattFiniteStickList n 1 u))
      (prattWalkUniformProduct.map (prattUniformPrefix n)) := by
    rw [eqP]
    exact hF.aestronglyMeasurable
  have h := integral_map (pratt_uniform_prefix_measurable n).aemeasurable meas
  rw [eqP,pratt_finite_stick_actual_product_jacobian n 1 zero_lt_one F hF] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with U
  congr 1
  rw [pratt_finite_stick_list_matches_actual_prefix]
  simp only [one_mul]

theorem pratt_actual_stick_prefix_simplex_total_mass (n : ℕ) :
    prattLabelSimplexDensityIntegral n 1 (fun _ => 1) = 1 :=
  pratt_label_stick_simplex_density_normalizes n 1 zero_lt_one

end
end Pratt

#print axioms Pratt.pratt_actual_stick_prefix_simplex_jacobian
#print axioms Pratt.pratt_actual_stick_prefix_simplex_total_mass
