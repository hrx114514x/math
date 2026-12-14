import Suite.PrattResumeLabelDepthAtomicMarkov
import Suite.PrattResumeLabelDepthMarkedTightness
import Suite.PrattResumeLabelDepthRealCompactification
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000

def prattActualRootMarkLaw (B : ℕ→ℝ) (u : ℝ) : ProbabilityMeasure ℝ :=
  let Q := prattLabelExpPrimeCut u
  if h : Q.Nonempty then
    prattLabelFiniteAtomicProbability Q (fun _=>1) B
     (fun _ _=>zero_le_one) (by
       rw [Finset.sum_const,nsmul_eq_mul,mul_one]
       exact_mod_cast h.card_pos)
  else ⟨Measure.dirac 0,⟨Measure.dirac_apply_of_mem (mem_univ _)⟩⟩

theorem pratt_actual_root_mark_law_integral (B : ℕ→ℝ) (u : ℝ)
    (hQ : (prattLabelExpPrimeCut u).Nonempty) (F : ℝ→ℝ) :
    (∫ x,F x ∂(prattActualRootMarkLaw B u:Measure ℝ))=
      (∑ q∈prattLabelExpPrimeCut u,F (B q))/((prattLabelExpPrimeCut u).card:ℝ) := by
  unfold prattActualRootMarkLaw
  rw [dif_pos hQ,pratt_label_finite_atomic_probability_integral]
  simp [nsmul_eq_mul]

theorem pratt_actual_root_mark_law_tight (H : PrattLabelsExternalH) (B : ℕ→ℝ)
    (K : ℝ) (hK : 0≤K) (hQ : ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K) :
    ∀ a : ℝ≥0∞,a<1→∃ R : ℝ,0<R ∧
      ∀ᶠ u : ℝ in atTop, a≤(prattActualRootMarkLaw B u:Measure ℝ) (Icc (-R) R) := by
  intro a ha
  obtain ⟨R,hR,hA⟩:=pratt_label_atomic_markov_scale K hK a ha
  refine ⟨R,hR,?_⟩
  filter_upwards [hQ,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)]
    with u hQ hC hu
  let Q := prattLabelExpPrimeCut u
  have hu₀ : 0<u := by linarith
  have hQc : (0:ℝ)<Q.card := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hC
  have hQ' : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQc)
  have hC' : (∑ q∈Q,(B q)^2)≤K*(Q.card:ℝ) :=
    (div_le_iff₀ hQc).mp hQ
  unfold prattActualRootMarkLaw
  rw [dif_pos hQ']
  apply hA.trans
  have H := pratt_label_finite_atomic_probability_markov Q (fun _=>1) B (fun _ _=>zero_le_one)
    (show 0<∑ _q∈Q,(1:ℝ) by simpa [nsmul_eq_mul] using hQc) id K R hR
    (by simpa [nsmul_eq_mul] using hC')
  exact H

theorem pratt_actual_root_mark_law_subsequence (H : PrattLabelsExternalH) (B : ℕ→ℝ)
    (K : ℝ) (hK : 0≤K) (hQ : ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K)
    (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) :
    ∃ m : ℕ→ℕ,StrictMono m ∧ ∃ ν : ProbabilityMeasure ℝ,
      Tendsto ((prattActualRootMarkLaw B∘u)∘m) atTop (𝓝 ν) := by
  apply pratt_label_tight_probability_open_subsequence
    prattLabelRealMarkCompactification pratt_label_real_mark_compactification_open
  intro a ha
  obtain ⟨R,_hR,h⟩:=pratt_actual_root_mark_law_tight H B K hK hQ a ha
  exact ⟨Icc (-R) R,isCompact_Icc,hu.eventually h⟩

def PrattRootMarkLimitSet (B : ℕ→ℝ) : Set (ProbabilityMeasure ℝ) :=
  {ν | ∃ u : ℕ→ℝ,Tendsto u atTop atTop ∧ Tendsto (prattActualRootMarkLaw B∘u) atTop (𝓝 ν)}

theorem pratt_actual_root_mark_limit_universal_test (H : PrattLabelsExternalH) (B : ℕ→ℝ)
    (K : ℝ) (hK : 0≤K) (hQ : ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K)
    (F : ℝ→ᵇℝ) (L U : ℝ)
    (hC : ∀ ν∈PrattRootMarkLimitSet B,
      (∫ x,F x ∂(ν:Measure ℝ))∈Icc L U) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ u : ℝ in atTop,
      (∫ x,F x ∂(prattActualRootMarkLaw B u:Measure ℝ))∈Ioo (L-ε) (U+ε) := by
  by_contra! hb
  obtain ⟨u,hu,hB⟩:=exists_seq_forall_of_frequently (Filter.not_eventually.mp hb)
  obtain ⟨m,hm,ν,hν⟩:=pratt_actual_root_mark_law_subsequence H B K hK hQ u hu
  have hN : ν∈PrattRootMarkLimitSet B :=
    ⟨u∘m,hu.comp hm.tendsto_atTop,hν⟩
  have hOut := hC ν hN
  have hN' : (∫ x,F x ∂(ν:Measure ℝ))∈Ioo (L-ε) (U+ε) :=
    ⟨(sub_lt_self L hε).trans_le hOut.1,hOut.2.trans_lt (lt_add_of_pos_right U hε)⟩
  have hW := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν F).eventually
    (Ioo_mem_nhds hN'.1 hN'.2)
  obtain ⟨n,hn⟩:=hW.exists
  exact hB (m n) hn

#print axioms pratt_actual_root_mark_law_subsequence
#print axioms pratt_actual_root_mark_limit_universal_test
end
end Pratt
