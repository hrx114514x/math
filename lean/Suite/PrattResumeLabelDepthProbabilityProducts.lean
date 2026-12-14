import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

def prattLabelTensor (f : C(X,ℝ)) (g : C(Y,ℝ)) : C(X×Y,ℝ) :=
  ⟨fun z=>f z.1*g z.2,(f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

def prattLabelTensorGenerators : Set C(X×Y,ℝ) :=
  {h | ∃ f : C(X,ℝ),∃ g : C(Y,ℝ),h=prattLabelTensor f g}

def prattLabelTensorAlgebra : Subalgebra ℝ C(X×Y,ℝ) := by
  let S := prattLabelTensorGenerators (X:=X) (Y:=Y)
  let T := Submodule.span ℝ S
  refine { carrier := T
           add_mem' := fun hx hy=>T.add_mem hx hy
           zero_mem' := T.zero_mem
           one_mem' := ?_
           mul_mem' := ?_
           algebraMap_mem' := ?_ }
  · intro a b ha hb
    refine Submodule.span_induction₂ (p:=fun x y _ _=>x*y∈T) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨f,g,rfl⟩ ⟨f',g',rfl⟩
      exact Submodule.subset_span ⟨f*f',g*g',by ext z; simp [prattLabelTensor]; ring⟩
    · intro _ _; simpa using T.zero_mem
    · intro _ _; simpa using T.zero_mem
    · intro x y z _ _ _ hx hy; rw [add_mul]; exact T.add_mem hx hy
    · intro x y z _ _ _ hy hz; rw [mul_add]; exact T.add_mem hy hz
    · intro r x y _ _ h; rw [smul_mul_assoc]; exact T.smul_mem r h
    · intro r x y _ _ h; rw [mul_smul_comm]; exact T.smul_mem r h
  · apply Submodule.subset_span
    exact ⟨1,1,by ext z; simp [prattLabelTensor]⟩
  · intro r
    apply Submodule.subset_span
    exact ⟨ContinuousMap.const _ r,1,by ext z; simp [prattLabelTensor]⟩

theorem pratt_label_tensor_algebra_separates :
    (prattLabelTensorAlgebra (X:=X) (Y:=Y)).SeparatesPoints := by
  intro z z' h
  by_cases hx : z.1=z'.1
  · have hy : z.2≠z'.2 := fun hy=>h (Prod.ext hx hy)
    let g : C(Y,ℝ) := ⟨fun y=>dist y z.2,continuous_id.dist continuous_const⟩
    refine ⟨⇑(prattLabelTensor (1 : C(X,ℝ)) g),⟨prattLabelTensor 1 g,?_,rfl⟩,?_⟩
    · change prattLabelTensor 1 g∈Submodule.span ℝ prattLabelTensorGenerators
      exact Submodule.subset_span ⟨1,g,rfl⟩
    simpa [prattLabelTensor,g,dist_eq_zero] using Ne.symm hy
  · let f : C(X,ℝ) := ⟨fun x=>dist x z.1,continuous_id.dist continuous_const⟩
    refine ⟨⇑(prattLabelTensor f (1 : C(Y,ℝ))),⟨prattLabelTensor f 1,?_,rfl⟩,?_⟩
    · change prattLabelTensor f 1∈Submodule.span ℝ prattLabelTensorGenerators
      exact Submodule.subset_span ⟨f,1,rfl⟩
    simpa [prattLabelTensor,f,dist_eq_zero] using Ne.symm hx

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem pratt_label_integral_continuous_lipschitz {S : Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ProbabilityMeasure S) (f g : C(S,ℝ)) :
    |(∫ x,f x ∂(μ:Measure S))-(∫ x,g x ∂(μ:Measure S))|≤‖f-g‖ := by
  have hi (f : C(S,ℝ)) : Integrable f (μ:Measure S) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←integral_sub (hi f) (hi g),←Real.norm_eq_abs]
  simpa [Measure.real] using (norm_integral_le_of_norm_le_const (μ:=(μ:Measure S)) (C:=‖f-g‖)
    (Eventually.of_forall (fun x=>ContinuousMap.norm_coe_le_norm (f-g) x)))

theorem pratt_label_probability_product_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι→ProbabilityMeasure X} {ν : ι→ProbabilityMeasure Y}
    {μ₀ : ProbabilityMeasure X} {ν₀ : ProbabilityMeasure Y}
    (hμ : Tendsto μ l (𝓝 μ₀)) (hν : Tendsto ν l (𝓝 ν₀)) :
    Tendsto (fun n=>(μ n).prod (ν n)) l (𝓝 (μ₀.prod ν₀)) := by
  let I (p : ProbabilityMeasure (X×Y)) (h : C(X×Y,ℝ)) := ∫ z,h z ∂(p:Measure (X×Y))
  have hi (p : ProbabilityMeasure (X×Y)) (h : C(X×Y,ℝ)) : Integrable h (p:Measure (X×Y)) :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hμ' (f : C(X,ℝ)) :
      Tendsto (fun n=>∫ x,f x ∂(μ n:Measure X)) l (𝓝 (∫ x,f x ∂(μ₀:Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (ContinuousMap.equivBoundedOfCompact X ℝ f)
  have hν' (g : C(Y,ℝ)) :
      Tendsto (fun n=>∫ y,g y ∂(ν n:Measure Y)) l (𝓝 (∫ y,g y ∂(ν₀:Measure Y))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (ContinuousMap.equivBoundedOfCompact Y ℝ g)
  have hSpan (h : C(X×Y,ℝ)) (hh : h∈prattLabelTensorAlgebra) :
      Tendsto (fun n=>I ((μ n).prod (ν n)) h) l (𝓝 (I (μ₀.prod ν₀) h)) := by
    change h∈Submodule.span ℝ prattLabelTensorGenerators at hh
    induction hh using Submodule.span_induction with
    | mem _ hh =>
      obtain ⟨f,g,rfl⟩:=hh
      simpa only [I,ProbabilityMeasure.toMeasure_prod,prattLabelTensor,ContinuousMap.coe_mk,
        integral_prod_mul] using (hμ' f).mul (hν' g)
    | zero => simpa [I] using (tendsto_const_nhds : Tendsto (fun _ : ι=>(0:ℝ)) l (𝓝 0))
    | add f g _ _ hf hg =>
      simpa only [I,ContinuousMap.add_apply,integral_add (hi _ f) (hi _ g)] using hf.add hg
    | smul r f _ hf =>
      simpa only [I,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using hf.const_mul r
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro h
  let f : C(X×Y,ℝ) := h.toContinuousMap
  change Tendsto (fun n=>I ((μ n).prod (ν n)) f) l (𝓝 (I (μ₀.prod ν₀) f))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      _ pratt_label_tensor_algebra_separates f (ε/3) (by positivity)
  have H := Metric.tendsto_nhds.mp (hSpan g.val g.property) (ε/3) (by positivity)
  filter_upwards [H] with n hn
  have h₁ := pratt_label_integral_continuous_lipschitz ((μ n).prod (ν n)) g.val f
  have h₂ := pratt_label_integral_continuous_lipschitz (μ₀.prod ν₀) g.val f
  unfold I at hn ⊢
  rw [Real.dist_eq] at hn ⊢
  have hh := abs_add_le ((∫ z,f z ∂((μ n).prod (ν n)).toMeasure)-
      (∫ z,g.val z ∂((μ n).prod (ν n)).toMeasure))
    ((∫ z,g.val z ∂((μ n).prod (ν n)).toMeasure)-(∫ z,f z ∂(μ₀.prod ν₀).toMeasure))
  rw [show ∀ a b c : ℝ,a-b+(b-c)=a-c by intros; ring,abs_sub_comm _ (∫ z,g.val z ∂((μ n).prod (ν n)).toMeasure)] at hh
  have hh' := abs_add_le ((∫ z,g.val z ∂((μ n).prod (ν n)).toMeasure)-
      (∫ z,g.val z ∂(μ₀.prod ν₀).toMeasure))
    ((∫ z,g.val z ∂(μ₀.prod ν₀).toMeasure)-(∫ z,f z ∂(μ₀.prod ν₀).toMeasure))
  rw [show ∀ a b c : ℝ,a-b+(b-c)=a-c by intros; ring] at hh'
  linarith only [hh,hh',h₁,h₂,hg,hn]

#print axioms pratt_label_probability_product_tendsto
end
end Pratt
