import Suite.PrattResumeAPLemma

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Apply the actual AP lemma simultaneously to linearly many multiplier bands,
    with the manuscript's negligible-set scale exp(-η log Q/(2 log log Q)).
    I is the selected finite family of middle dyads; dyads above 2 log Q
    are treated separately by a pointwise sieve. -/
theorem pratt_manuscript_AP_simultaneous :
    ∃ B A : ℝ, 10 < B ∧ 0 < A ∧ ∀ (Q : ℕ) (η : ℝ) (I : Finset ℕ),
      Real.exp (10000 + Real.exp 2) ≤ (Q:ℝ) → 0 < η → η ≤ 1/4 →
      let ℓ := Real.log (Q:ℝ)
      let U := Real.log ℓ
      let H := η*ℓ/U
      22*U^2 ≤ η*ℓ → (I.card:ℝ) ≤ 5*ℓ →
      (∀ M ∈ I, 0 < M ∧ B*U ≤ Real.log (M:ℝ) ∧ Real.log (M:ℝ) ≤ 2*ℓ) →
      let E := I.biUnion (fun M =>
          (Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
            A*(M:ℝ)*((1+H/Real.log (M:ℝ))/ℓ+
              1/(Real.log (M:ℝ)*(1+Real.log (Real.log (M:ℝ)/U))^2)) <
                (dyadicPrimeSuccessorCount M (Q+1+j):ℝ)))
      (E.card:ℝ) ≤ (Q:ℝ)*Real.exp (-H/2) := by
  classical
  obtain ⟨B,A,hB,hA,hAP⟩ := pratt_manuscript_AP_lemma
  refine ⟨B,A,hB,hA,?_⟩
  intro Q η I hQ hη hη'
  dsimp only
  intro hUscale hIcard hI
  let ℓ := Real.log (Q:ℝ)
  let U := Real.log ℓ
  let H := η*ℓ/U
  let Bad (M : ℕ) := (Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
        A*(M:ℝ)*((1+H/Real.log (M:ℝ))/ℓ+
          1/(Real.log (M:ℝ)*(1+Real.log (Real.log (M:ℝ)/U))^2)) <
            (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))
  change ((I.biUnion Bad).card:ℝ) ≤ (Q:ℝ)*Real.exp (-H/2)
  have hQ' : 1 < (Q:ℝ) := by
    have e := Real.add_one_le_exp (10000 + Real.exp 2)
    linarith [Real.exp_pos 2]
  have hℓ : 0 < ℓ := Real.log_pos hQ'
  have hU : 2 ≤ U := (pratt_ap_large_Q_log_conditions Q hQ).2.1
  have hUp : 0 < U := by linarith
  have hHU : 22*U ≤ H := by
    apply (le_div_iff₀ hUp).mpr
    linear_combination hUscale
  have hH : 1 ≤ H := by linarith
  have hHmax : H ≤ ℓ/4 := by
    apply (div_le_iff₀ hUp).mpr
    have h₁ := mul_le_mul_of_nonneg_right hη' hℓ.le
    have h₂ := mul_le_mul_of_nonneg_left (show (1:ℝ)≤U by linarith)
      (show 0≤ℓ/4 by positivity)
    linarith
  have hBad (M : ℕ) (hM : M ∈ I) :
      ((Bad M).card:ℝ) ≤ 2*(Q:ℝ)*Real.exp (-H) := by
    obtain ⟨hM₀,hM₁,hM₂⟩ := hI M hM
    exact hAP Q M H hQ hM₀ hM₁ hM₂ hH hHmax
  have hCard : ((I.biUnion Bad).card:ℝ) ≤
      (I.card:ℝ)*(2*(Q:ℝ)*Real.exp (-H)) := by
    calc
      _ ≤ ∑ M ∈ I,((Bad M).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ M ∈ I,2*(Q:ℝ)*Real.exp (-H) := Finset.sum_le_sum hBad
      _ = _ := by simp
  have hExp : 2*(I.card:ℝ) ≤ Real.exp (H/2) := by
    calc
      _ ≤ 10*ℓ := by linarith
      _ ≤ Real.exp (10*U)*Real.exp U := by
        rw [Real.exp_log hℓ]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (10*U)]) hℓ.le
      _ = Real.exp (11*U) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (2*(I.card:ℝ))*((Q:ℝ)*Real.exp (-H)) := hCard.trans_eq (by ring)
    _ ≤ Real.exp (H/2)*((Q:ℝ)*Real.exp (-H)) :=
      mul_le_mul_of_nonneg_right hExp (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

#print axioms pratt_manuscript_AP_simultaneous
end
end Pratt
