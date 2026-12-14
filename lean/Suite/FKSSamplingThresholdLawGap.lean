import Suite.FKSSamplingThresholdGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The short-band comparison needs a clique gap of the actual sampled
law, not feasibility of the larger target in the old envelope. -/
def HasSamplingLawCliqueGap (ed : E→Finset V) (P : Finset E→ℝ) (n : ℕ) : Prop :=
  ∀ Q,IsIntersectingSubset ed Q → (∑ e∈Q,marginal P e)≤1-samplingEps n

/-- Pointwise short-band gap bound from the original live finite law,
two local insertion tests, and the true reduced clique gap. -/
theorem actual_threshold_loss_gap_of_law_gap (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (n : ℕ) (hn : 2≤n) (P : Finset E→ℝ) (Bad : Finset E→Prop)
    (hτ : 0<τ) (hσ : 0<σ) (hσ' : σ≤1/1000)
    (hp : ∀ m,0≤P m) (hP : (∑ m,P m)=1)
    (hH : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty)
    (hReduced : HasSamplingLawCliqueGap ed P n)
    (hMarked : ∀ s,0<P s→¬Bad s→(priceHigh h τ s).Nonempty)
    (hTest₁ : ∀ t,0<P t→¬Bad t→∀ e,τ≤h e →
      (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+σ*τ)
    (hTest₂ : ∀ s,0<P s→¬Bad s→∀ f g,τ≤h f→τ≤h g→Disjoint (ed f) (ed g) →
      (∑ q∈insertionMove ed s {f,g},h q)≤(∑ q∈s,h q)+σ*τ)
    (ρ : ℝ) (hBad : sampleBadMass P Bad≤ρ) :
    samplingEps n≤thresholdNontrivialLinks ed h τ P + 2*highLowLoss ed h τ P/σ+2*ρ := by
  classical
  let K := markedBadBudget ed h τ σ
  let B (s : Finset E) : ℝ := if Bad s then 1 else 0
  have hK (s t : Finset E) : 0≤K s t := marked_bad_budget_nonneg ed h τ σ s t hτ hσ hH
  have hBr := sample_bad_mass_nonneg P Bad hp
  have hEps : samplingEps n≤1 := (samplingEps_small n hn).2.trans (by norm_num)
  have hRow (s : Finset E) (hs : 0<P s) :
      samplingEps n≤sampleBadMass P Bad+(∑ t,P t*K s t)+B s := by
    by_cases HB : Bad s
    · have hh : B s=1 := if_pos HB
      have hPos : 0≤(∑ t,P t*K s t) := Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (hK s t))
      linarith only [hEps,hh,hPos,hBr]
    · obtain ⟨e,he⟩ := hMarked s hs HB
      have heH := (Finset.mem_filter.mp he).2
      have HQ := acceptable_partner_intersecting ed h τ σ s e hτ hσ' heH hne hH (hTest₂ s hs HB)
      have Hgap : (∑ f∈acceptablePartners ed h τ σ s e,marginal P f)≤1-samplingEps n :=
        hReduced _ HQ
      have H := fixed_marked_edge_loss_gap ed h τ σ (samplingEps n) s e P Bad hτ hσ
        (lt_of_le_of_lt hσ' (by norm_num)) hp hP hH hne he
        (fun t ht HB=>hTest₁ t ht HB e heH) Hgap
      simpa only [B,if_neg HB,add_zero] using H
  have hPoint (s : Finset E) :
      P s*samplingEps n≤P s*(sampleBadMass P Bad+(∑ t,P t*K s t)+B s) := by
    by_cases hs : P s=0
    · simp [hs]
    · exact mul_le_mul_of_nonneg_left (hRow s (lt_of_le_of_ne (hp s) (Ne.symm hs))) (hp s)
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hPoint s)
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hP,one_mul] at HH
  have hBB : (∑ s,P s*B s)=sampleBadMass P Bad := by simp only [B,sampleBadMass,mul_ite,mul_one,mul_zero]
  have hKK : (∑ s,P s*(∑ t,P t*K s t))=independentMean P K :=
    (independentMean_iterated P K).symm
  rw [hBB,hKK,marked_bad_mean_exact] at HH
  linarith only [HH,hBad]

#print axioms actual_threshold_loss_gap_of_law_gap
end
end FKS
