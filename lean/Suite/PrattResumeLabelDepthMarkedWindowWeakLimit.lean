import Suite.PrattResumeLabelDepthMarkedWindowWeak
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 2300000

abbrev PrattMarkedSpace := Icc (0:ℝ) 1×ℝ

def prattMarkIoc (s t : ℝ) : Set PrattMarkedSpace := {z | z.1.val∈Ioc s t}

def prattMarkIic (s : ℝ) : Set PrattMarkedSpace := {z | z.1.val≤s}

theorem pratt_label_marked_window_measure (μ : ProbabilityMeasure PrattMarkedSpace)
    (s t : ℝ) (hst : s≤t) :
    (μ:Measure PrattMarkedSpace).real (prattMarkIoc s t)=
      (μ:Measure PrattMarkedSpace).real (prattMarkIic t)-
        (μ:Measure PrattMarkedSpace).real (prattMarkIic s) := by
  have hE : prattMarkIoc s t=prattMarkIic t \ prattMarkIic s := by
    ext z
    simp only [prattMarkIoc,prattMarkIic,Set.mem_setOf_eq,Set.mem_diff,Set.mem_Ioc,not_le]
    tauto
  have hs : MeasurableSet (prattMarkIic s) :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
  rw [hE]
  have hh : prattMarkIic s⊆prattMarkIic t := fun z hz=>show z.1.val≤t from hz.trans hst
  exact measureReal_diff (μ:=(μ:Measure PrattMarkedSpace)) hh hs

def prattLabelMarkedSoftBCF (F : PrattBoundedSmoothTest) (s t r C : ℝ)
    (hC : 0≤C) (hF : ∀ x,|F.f x|≤C) : PrattMarkedSpace →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z=>F.f z.2 * prattLabelSoftWindow s t r z.1.val,
      (F.cont.comp continuous_snd).mul ((pratt_label_soft_window_continuous s t r).comp
        (continuous_subtype_val.comp continuous_fst))⟩
    (2*C) (fun x y=>by
      rw [Real.dist_eq]
      change |F.f x.2*prattLabelSoftWindow s t r x.1.val-F.f y.2*prattLabelSoftWindow s t r y.1.val|≤2*C
      have h (z : PrattMarkedSpace) : |F.f z.2*prattLabelSoftWindow s t r z.1.val|≤C := by
        obtain ⟨h0,h1⟩:=pratt_label_soft_window_range s t r z.1.val
        rw [abs_mul,abs_of_nonneg h0]
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hF z.2)
      exact (abs_sub _ _).trans ((add_le_add (h x) (h y)).trans_eq (by ring)))

theorem pratt_label_marked_window_weak_test
    (μ : ℕ→ProbabilityMeasure PrattMarkedSpace) (ν : ProbabilityMeasure PrattMarkedSpace)
    (hν : Tendsto μ atTop (𝓝 ν))
    (hm : ∀ a : ℝ,0≤a→a≤1→
      Tendsto (fun n=>(μ n:Measure PrattMarkedSpace).real (prattMarkIic a)) atTop (𝓝 a))
    (hνM : ∀ a : ℝ,0≤a→a≤1→(ν:Measure PrattMarkedSpace).real (prattMarkIic a)=a)
    (F : PrattBoundedSmoothTest) (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t<1) :
    Tendsto (fun n=>∫ z in prattMarkIoc s t,F.f z.2 ∂(μ n:Measure PrattMarkedSpace))
      atTop (𝓝 (∫ z in prattMarkIoc s t,F.f z.2 ∂(ν:Measure PrattMarkedSpace))) := by
  obtain ⟨C,hF⟩:=F.bound
  have hC : 0≤C := (abs_nonneg _).trans (hF 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r : ℝ := min ((1-t)/2) (ε/(16*(C+1)))
  have hr : 0<r := lt_min (by linarith) (by positivity)
  have hr' : t+r≤1 := by unfold r; linarith [min_le_left ((1-t)/2) (ε/(16*(C+1)))]
  have hsmall : 5*C*r≤ε/2 := by
    have h := min_le_right ((1-t)/2) (ε/(16*(C+1)))
    have q := (le_div_iff₀ (by positivity : 0<16*(C+1))).mp h
    change 5*C*(min ((1-t)/2) (ε/(16*(C+1))))≤_
    nlinarith only [q,mul_nonneg hC hr.le,hr.le]
  let E := prattMarkIoc s (s+r) ∪ prattMarkIoc t (t+r)
  have hMeas (a : ℝ) (ha : 0≤a) (ha' : a+r≤1) :
      Tendsto (fun n=>(μ n:Measure PrattMarkedSpace).real (prattMarkIoc a (a+r))) atTop (𝓝 r) := by
    have H := (hm (a+r) (by linarith) ha').sub (hm a ha (by linarith))
    simpa only [←pratt_label_marked_window_measure _ a (a+r) (le_add_of_nonneg_right hr.le),
      add_sub_cancel_left] using H
  have hMu : ∀ᶠ n in atTop,(μ n:Measure PrattMarkedSpace).real E≤3*r := by
    have H := (hMeas s hs (by linarith)).add (hMeas t (hs.trans hst.le) hr')
    filter_upwards [H.eventually (Iic_mem_nhds (show r+r<3*r by linarith))] with n hn
    exact (measureReal_union_le _ _).trans hn
  have hNu : (ν:Measure PrattMarkedSpace).real E≤2*r := by
    refine (measureReal_union_le _ _).trans ?_
    rw [pratt_label_marked_window_measure ν s (s+r) (le_add_of_nonneg_right hr.le),
      pratt_label_marked_window_measure ν t (t+r) (le_add_of_nonneg_right hr.le),
      hνM (s+r) (by linarith) (by linarith),hνM s hs (by linarith),
      hνM (t+r) (by linarith) hr',hνM t (hs.trans hst.le) ht.le]
    linarith
  let G := prattLabelMarkedSoftBCF F s t r C hC hF
  have hS := Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν G)
    (ε/2) (by positivity)
  filter_upwards [hMu,hS] with n hn hsn
  have hn' := (pratt_label_marked_soft_window_error (μ n) F C hC hF s t r hr).trans
    (mul_le_mul_of_nonneg_left hn hC)
  have hν' := (pratt_label_marked_soft_window_error ν F C hC hF s t r hr).trans
    (mul_le_mul_of_nonneg_left hNu hC)
  rw [Real.dist_eq] at hsn ⊢
  let a := ∫ z in prattMarkIoc s t,F.f z.2 ∂(μ n:Measure PrattMarkedSpace)
  let b := ∫ z,G z ∂(μ n:Measure PrattMarkedSpace)
  let c := ∫ z,G z ∂(ν:Measure PrattMarkedSpace)
  let d := ∫ z in prattMarkIoc s t,F.f z.2 ∂(ν:Measure PrattMarkedSpace)
  change |a-b|≤C*(3*r) at hn'
  change |d-c|≤C*(2*r) at hν'
  change |b-c|<ε/2 at hsn
  change |a-d|<ε
  have H₁ := abs_sub_le a b d
  have H₂ := abs_sub_le b c d
  rw [abs_sub_comm c d] at H₂
  nlinarith only [H₁,H₂,hn',hν',hsn,hsmall]

#print axioms pratt_label_marked_window_weak_test
end
end Pratt
