import Suite.PrattResumeLabelAncestorLimit
import Suite.PrattResumeLabelPrincipalFinal
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_mean_error_implies_probability (P : ℝ→Finset ℕ) (f : ℕ→ℝ)
    (h : Tendsto (fun x : ℝ=>(∑ p∈P x,|f p|)/((P x).card:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun x : ℝ=>(((P x).filter (fun p=>δ≤|f p|)).card:ℝ)/((P x).card:ℝ))
      atTop (𝓝 0) := by
  have hT : Tendsto (fun x : ℝ=>(1/δ)*((∑ p∈P x,|f p|)/((P x).card:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (1/δ)
  apply squeeze_zero' (g:=fun x : ℝ=>(1/δ)*((∑ p∈P x,|f p|)/((P x).card:ℝ))) _ _ hT
  · exact Eventually.of_forall (fun x=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · apply Eventually.of_forall
    intro x
    let S := (P x).filter (fun p=>δ≤|f p|)
    have hB : (S.card:ℝ)*δ≤∑ p∈P x,|f p| := by
      calc
        _ = ∑ _p∈S,δ := by simp [nsmul_eq_mul]
        _ ≤ ∑ p∈S,|f p| := Finset.sum_le_sum (fun p hp=>(Finset.mem_filter.mp hp).2)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _=>abs_nonneg _)
    change (S.card:ℝ)/((P x).card:ℝ)≤(1/δ)*((∑ p∈P x,|f p|)/((P x).card:ℝ))
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ hδ).mpr hB

/-- Actual uniformly sampled vertex ancestry: for every prescribed valid
path, its conditional probability in the true sampled tree approaches
the same initial-distribution/Markov-cylinder value in mean and probability. -/
theorem pratt_labels_sampled_ancestors_source (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, Summable c ∧ (∀ q,q.Prime→0<c q) ∧ 0<(∑' q,c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ q : ℕ,q.Prime→∀ w : List ℕ,prattLabelUpWord q w →
        let L := c q/(∑' r,c r)*prattLabelUpWordProbability c q w
        (Tendsto (fun x : ℝ=>
          (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),|prattLabelAncestorProbability p q w-L|)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0)) ∧
        (∀ δ : ℝ,0<δ→Tendsto (fun x : ℝ=>
          ((((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter
            (fun p=>δ≤|prattLabelAncestorProbability p q w-L|)).card:ℝ)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0)) := by
  obtain ⟨c,hC,hP,hCs,hStrict,hTc,hSc,hNorm⟩:=pratt_labels_principal_source H
  have hC₀ : 0<(∑' q,c q) := by
    have H := hCs.sum_le_tsum {2} (fun q _=>hC q)
    simp only [Finset.sum_singleton] at H
    exact (hStrict 2 Nat.prime_two).trans_le H
  have hU : Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,|Real.log u*prattLabelRelativeNorm c p-2|)/
        ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_exp,prattLabelExpPrimeCut] using hNorm.comp Real.tendsto_exp_atTop
  refine ⟨c,hCs,hStrict,hC₀,hTc,?_⟩
  intro q hq w hw L
  have he : L=c (w.getLastD q)/(∑' r,c r) := by
    unfold L
    rw [pratt_label_up_word_prob_telescopes c hStrict q hq w hw]
    field_simp [(hStrict q hq).ne',hC₀.ne']
    ring
  have hM := pratt_label_ancestor_mean_limit H c hC hCs hC₀ hU q w hw
  have hX : Tendsto (fun x : ℝ=>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),|prattLabelAncestorProbability p q w-L|)/
        (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
    refine (hM.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp only [Function.comp_def,prattLabelExpPrimeCut,Real.exp_log (show 0<x by linarith),he]
  exact ⟨hX,fun δ hδ=>pratt_label_mean_error_implies_probability
    (fun x=>((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime)) (fun p=>prattLabelAncestorProbability p q w-L) hX δ hδ⟩

#print axioms pratt_labels_sampled_ancestors_source
end
end Pratt
