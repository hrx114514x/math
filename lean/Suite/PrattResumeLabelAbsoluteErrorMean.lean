import Suite.PrattResumeLabelMissingMassMean
import Suite.PrattResumeLabelSignedTotalDecay
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelRelativeNorm (c : ℕ→ℝ) (p : ℕ) : ℝ :=
  ∑' q,|prattLabelRelativeOccurrence p q-c q|

theorem pratt_label_absolute_error_mean (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hc₀ : c 0=0) (hCs : Summable c)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hScalar : ∀ ε : ℝ,0<ε→∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
        (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
          ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-1+ε)) :
    Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,|Real.log u*prattLabelRelativeNorm c p-2|)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
  have hMissing := pratt_label_missing_mass_mean H c hc hc₀ hCs hTc hScalar
  obtain ⟨K,hK,HK⟩:=hScalar (1/2) (by norm_num)
  have hOne : ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,|labelCost (fun _=>1) p/Real.log (p:ℝ)-(∑' q,c q)|^2)/
        ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-(1/2:ℝ)) := by
    filter_upwards [HK] with u h
    simpa only [one_mul,show (-1:ℝ)+1/2= -(1/2:ℝ) by norm_num]
      using h (fun _=>1) (fun _ _=>by norm_num)
  let f (p : ℕ) := labelCost (fun _=>1) p/Real.log (p:ℝ)-(∑' q,c q)
  let E (u : ℝ) := Real.log u*((∑ p∈prattLabelExpPrimeCut u,|f p|)/((prattLabelExpPrimeCut u).card:ℝ))
  have hSigned : Tendsto E atTop (𝓝 0) := pratt_label_signed_total_mean_decay H c K hK hOne
  have hT : Tendsto (fun u:ℝ=>2*prattLabelMeanAbsDeficit c u+E u) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hMissing.const_mul 2).add hSigned
  apply squeeze_zero' (g:=fun u:ℝ=>2*prattLabelMeanAbsDeficit c u+E u) _ _ hT
  · exact Eventually.of_forall (fun u=>div_nonneg
      (Finset.sum_nonneg (fun p hp=>abs_nonneg _)) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℝ),pratt_labels_prime_count_real_lower H] with u hu hPc
    let P := prattLabelExpPrimeCut u
    have hPC : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hPc
    have hL := Real.log_nonneg hu
    have hPoint (p : ℕ) (hp : p∈P) :
        |Real.log u*prattLabelRelativeNorm c p-2|≤
          2*|Real.log u*prattActualMissingMass c p-1|+Real.log u*|f p| := by
      have hpP := (Finset.mem_filter.mp hp).2
      let v := prattLabelRelativeOccurrence p
      have hv (q : ℕ) : 0≤v q := by
        unfold v prattLabelRelativeOccurrence
        exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le))
      obtain ⟨hV,hVT⟩:=pratt_label_occurrence_scalar p hpP (fun _=>1)
      simp only [one_mul] at hV hVT
      have hId : prattLabelRelativeNorm c p=2*prattActualMissingMass c p+f p := by
        unfold prattLabelRelativeNorm prattActualMissingMass f
        rw [pratt_label_infinite_deficit_identity c v hv hc hCs hV,hV.tsum_sub hCs,hVT]
      rw [hId,show Real.log u*(2*prattActualMissingMass c p+f p)-2 =
        2*(Real.log u*prattActualMissingMass c p-1)+Real.log u*f p by ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul (Real.log u),abs_of_nonneg hL]
    change (∑ p∈P,|Real.log u*prattLabelRelativeNorm c p-2|)/(P.card:ℝ)≤
      2*((∑ p∈P,|Real.log u*prattActualMissingMass c p-1|)/(P.card:ℝ))+
        Real.log u*((∑ p∈P,|f p|)/(P.card:ℝ))
    apply (div_le_iff₀ hPC).mpr
    calc
      _ ≤ ∑ p∈P,(2*|Real.log u*prattActualMissingMass c p-1|+Real.log u*|f p|) :=
        Finset.sum_le_sum hPoint
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]; field_simp [hPC.ne']

#print axioms pratt_label_absolute_error_mean
end
end Pratt
