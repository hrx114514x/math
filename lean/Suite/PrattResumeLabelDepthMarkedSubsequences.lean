import Suite.PrattResumeLabelDepthMarkedRootRecursion
import Suite.PrattResumeLabelDepthMarkedMassTight
import Suite.PrattResumeLabelDepthRealCompactification
import Suite.PrattResumeLabelDepthAtomicMarkov
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelMarkedLawWeight (q : ℕ) : ℝ := Real.log (q:ℝ)/((q:ℝ)-1)

def prattLabelMarkedLawPosition (u : ℝ) (q : ℕ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 (prattLabelChildMass u q)), le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem pratt_label_marked_law_position_exact (u : ℝ) (hu : 0<u) {q : ℕ}
    (hq : q∈prattLabelExpPrimeCut u) :
    (prattLabelMarkedLawPosition u q : ℝ)=prattLabelChildMass u q := by
  obtain ⟨hqI,hqP⟩:=Finset.mem_filter.mp hq
  have hL : (q:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hqI).2
  have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
  have hLog : 0≤Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hqP.one_lt.le)
  change max 0 (min 1 (Real.log (q:ℝ)/u))=Real.log (q:ℝ)/u
  rw [min_eq_right ((div_le_iff₀ hu).mpr (by simpa only [one_mul,Real.log_exp] using Real.log_le_log hq0 hL)),
    max_eq_right (div_nonneg hLog hu.le)]

theorem pratt_label_marked_law_weight_nonneg (u : ℝ) (q : ℕ) (hq : q∈prattLabelExpPrimeCut u) :
    0≤prattLabelMarkedLawWeight q := by
  have hp := (Finset.mem_filter.mp hq).2
  have hq' : (1:ℝ)≤q := by exact_mod_cast hp.one_lt.le
  unfold prattLabelMarkedLawWeight
  exact div_nonneg (Real.log_nonneg hq') (sub_nonneg.mpr hq')

def prattLabelNormalizedMarkedLaw (B : ℕ→ℝ) (u : ℝ) : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ) :=
  if h : 0<∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q then
    prattLabelFiniteAtomicProbability (prattLabelExpPrimeCut u) prattLabelMarkedLawWeight
      (fun q=>(prattLabelMarkedLawPosition u q,B q)) (pratt_label_marked_law_weight_nonneg u) h
  else ⟨Measure.dirac (⟨0,le_rfl,zero_le_one⟩,0),⟨Measure.dirac_apply_of_mem (mem_univ _)⟩⟩

theorem pratt_labels_depth_marked_law_subsequence (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q)
    (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) :
    let B := prattLabelNormalizedPathLength (∑' q,c q)
    ∃ m : ℕ→ℕ,StrictMono m ∧ ∃ ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ),
      Tendsto ((prattLabelNormalizedMarkedLaw B ∘ u)∘m) atTop (𝓝 ν) := by
  dsimp only
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  change ∃ m : ℕ→ℕ,StrictMono m ∧ ∃ ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ),
    Tendsto ((prattLabelNormalizedMarkedLaw B ∘ u)∘m) atTop (𝓝 ν)
  refine pratt_label_real_mark_law_subsequence (V:=(Icc (0:ℝ) 1 : Type)) (prattLabelNormalizedMarkedLaw B ∘ u) ?_
  obtain ⟨C,hC,hB⟩:=pratt_labels_depth_marked_mass_second_moment H c hTc hc
  let J := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  intro a ha
  obtain ⟨R,hR,hA⟩:=pratt_label_atomic_markov_scale (2*C) (by positivity) a ha
  refine ⟨R,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (max 1 (2*J)))] with n hn
  let v := u n
  have hv : 1≤v := (le_max_left _ _).trans hn
  let Q := prattLabelExpPrimeCut v
  let Z := ∑ q∈Q,prattLabelMarkedLawWeight q
  have hZ : v/2≤Z := by
    have hm := (abs_le.mp (pratt_label_marked_log_mass_prefix v hv)).1
    change -J≤Z-v at hm
    linarith only [hm,(le_max_right (1:ℝ) (2*J)).trans hn]
  have hz : 0<Z := (by linarith : 0<v/2).trans_le hZ
  have hB' : (∑ q∈Q,prattLabelMarkedLawWeight q*(B q)^2)≤(2*C)*Z := by
    refine (hB v hv).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hZ (show 0≤2*C by positivity)]
  change a≤(prattLabelNormalizedMarkedLaw B v:Measure (Icc (0:ℝ) 1×ℝ)) _
  rw [prattLabelNormalizedMarkedLaw,dif_pos hz]
  have hSet : univ×ˢ Icc (-R) R={y : Icc (0:ℝ) 1×ℝ | y.2∈Icc (-R) R} := by
    ext y; simp
  rw [hSet]
  exact hA.trans (pratt_label_finite_atomic_probability_markov Q prattLabelMarkedLawWeight
    (fun q=>(prattLabelMarkedLawPosition v q,B q)) (pratt_label_marked_law_weight_nonneg v) hz Prod.snd
    (2*C) R hR hB')

#print axioms pratt_labels_depth_marked_law_subsequence
end
end Pratt
