import Suite.PrattResumeLabelScalarTailFinal
import Suite.PrattResumeLabelAbsoluteErrorMean
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- The original principal label theorem, including the mean absolute
deviation constant two. Hughes's H remains the single explicit external
input; the two companion estimates are supplied by the native arithmetic. -/
theorem pratt_labels_principal_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,q.Prime→0<c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      (∀ ε : ℝ,0<ε→
        (∃ K : ℝ,0<K ∧ ∀ᶠ x : ℝ in atTop,
          ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
            (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
                |labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
              (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)≤K*(Real.log x)^(-1+ε)) ∧
        (∃ K : ℝ,0<K ∧ ∀ z : ℝ,3≤z →
          Summable (fun q : ℕ=>if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
          (∑' q : ℕ,if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)≤
            K*(Real.log z)^(-(3/2:ℝ)+ε))) ∧
      Tendsto (fun x : ℝ=>
        (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
          |Real.log (Real.log x)*prattLabelRelativeNorm c p-2|)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,hC,hP,hCs,hStrict,hTc,hScalar⟩:=pratt_labels_scalar_and_tail H
  refine ⟨c,hC,hP,hCs,hStrict,hTc,hScalar,?_⟩
  have hSc (ε : ℝ) (hε : 0<ε) : ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
        (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
          ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-1+ε) := by
    obtain ⟨K,hK,HK⟩:=(hScalar ε hε).1
    refine ⟨K,hK,?_⟩
    filter_upwards [Real.tendsto_exp_atTop.eventually HK] with u h
    intro g hg
    have hh := h g hg
    rw [Real.log_exp] at hh
    exact hh
  have hNorm := pratt_label_absolute_error_mean H c hC (hP 0 (by norm_num)) hCs hTc hSc
  refine (hNorm.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [Function.comp_def,prattLabelExpPrimeCut,Real.exp_log (show 0<x by linarith)]

#print axioms pratt_labels_principal_source
end
end Pratt
