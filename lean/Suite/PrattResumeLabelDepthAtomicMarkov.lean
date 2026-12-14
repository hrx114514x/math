import Suite.PrattResumeLabelDepthWeightedEmpirical
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000

variable {α X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

theorem pratt_label_finite_atomic_probability_markov
    (A : Finset α) (w : α→ℝ) (x : α→X) (hW : ∀ a∈A,0≤w a)
    (hA : 0<∑ a∈A,w a) (B : X→ℝ) (C R : ℝ) (hR : 0<R)
    (hC : (∑ a∈A,w a*(B (x a))^2)≤C*(∑ a∈A,w a)) :
    ENNReal.ofReal (1-C/R^2)≤
      (prattLabelFiniteAtomicProbability A w x hW hA : Measure X) {y | B y∈Icc (-R) R} := by
  classical
  let P := fun a=>B (x a)∈Icc (-R) R
  let In := A.filter P
  let Out := A.filter (fun a=>¬P a)
  let Z := ∑ a∈A,w a
  have hSplit : (∑ a∈In,w a)+(∑ a∈Out,w a)=Z :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hOut : (∑ a∈Out,w a)*R^2≤C*Z := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun a ha _=>mul_nonneg (hW a ha) (sq_nonneg _))).trans hC)
    intro a ha
    obtain ⟨ha,hx⟩:=Finset.mem_filter.mp ha
    refine mul_le_mul_of_nonneg_left ?_ (hW a ha)
    have hAbs : R < |B (x a)| := by
      by_contra! h
      exact hx (abs_le.mp h)
    exact ((pow_le_pow_left₀ hR.le hAbs.le 2).trans_eq (sq_abs _))
  rw [pratt_label_finite_atomic_probability_apply]
  apply ENNReal.ofReal_le_ofReal
  have hIN : A.filter (fun a=>x a∈{y | B y∈Icc (-R) R})=In := by
    ext a
    simp only [In,P,Finset.mem_filter,Set.mem_setOf_eq]
  suffices HH : 1-C/R^2≤(∑ a∈In,w a)/Z by
    convert HH using 2
    apply Finset.sum_congr
    · ext a; simp only [In,P,Finset.mem_filter,Set.mem_setOf_eq]
    · exact fun _ _=>rfl
  have hZ : 0<Z := hA
  have hR₂ : 0<R^2 := by positivity
  have h₁ := (le_div_iff₀ hR₂).mpr hOut
  have h₂ : (∑ a∈Out,w a)≤C/R^2*Z := h₁.trans_eq (by ring)
  apply (le_div_iff₀ hZ).mpr
  linarith only [h₂,hSplit,show (1-C/R^2)*Z=Z-C/R^2*Z by ring]

theorem pratt_label_atomic_markov_scale (C : ℝ) (hC : 0≤C) (a : ℝ≥0∞) (ha : a<1) :
    ∃ R : ℝ,0<R ∧ a≤ENNReal.ofReal (1-C/R^2) := by
  let r := a.toReal
  have hR : r<1 := by
    unfold r
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top ha
  let R := 1+Real.sqrt (C/(1-r))
  have hS : 0≤C/(1-r) := div_nonneg hC (by linarith)
  have hP : 0<R := by unfold R; positivity
  refine ⟨R,hP,?_⟩
  rw [←ENNReal.ofReal_toReal (ha.trans ENNReal.one_lt_top).ne]
  apply ENNReal.ofReal_le_ofReal
  change r≤1-C/R^2
  have hE : C/(1-r)≤R^2 := by
    rw [←Real.sq_sqrt hS]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) 2
  have hE' := (div_le_iff₀ (sub_pos.mpr hR)).mp hE
  have hE'' := (div_le_iff₀ (by positivity : 0<R^2)).mpr (hE'.trans_eq (mul_comm _ _))
  linarith only [hE'']

#print axioms pratt_label_finite_atomic_probability_markov
#print axioms pratt_label_atomic_markov_scale
end
end Pratt
