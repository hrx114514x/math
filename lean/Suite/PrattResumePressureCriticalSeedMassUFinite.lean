import Suite.PrattResumePressureCriticalSeedCover
namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Actual finite seed estimate in the source Uρ argument. The only
hypotheses after Uρ are the scalar window choice, the all-prime
height lower bound for log p, and a finite dyadic covering of that
window. Genuine suffix variation is not an additional premise. -/
theorem pratt_critical_seed_mass_from_U_finite {ρ : ℝ}
    (U : PrattCriticalGrowingTupleURho ρ) (η : ℝ) (hη : 0<η) (hηρ : η<ρ) :
    ∃ C : ℝ, 1≤C ∧ ∃ Q₀ : ℕ,
      ∀ (A b : ℝ) (h k j N : ℕ) (D : Finset ℕ), 0<b → 0<A → 0<k → 0<N →
      1≤j → k+N*j≤h → Real.log 2≤(h:ℝ)^A →
      A*Real.log (h:ℝ)-Real.log (b*(k:ℝ))≤(N:ℝ)*Real.log (3/2:ℝ) →
      (∀ r : ℕ, r.Prime → k≤height r → b*(height r:ℝ)≤Real.log (r:ℝ)) →
      (∀ s : ℕ, s.Prime → s≤prattCriticalSeedCutoff A h → b*(k:ℝ)≤Real.log (s:ℝ) →
        ∃ Q∈D, Q<s ∧ s≤2*Q) →
      (∀ Q∈D,Q₀≤Q ∧ 2≤Q ∧
        (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ))) →
      prattCriticalSeedMass A h≤
        ((((h-k+1:ℕ):ℝ)*C^(h-k)*((h:ℝ)^A/Real.log 2)^(1/4:ℝ)))*
          (∑ Q∈D, (Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*
            (Real.exp 2*Real.log (Q:ℝ)/(j:ℝ))^j) := by
  classical
  obtain ⟨C,hC,Q₀,F⟩ := pratt_critical_actual_dyad_and_suffix_mass U η hη hηρ
  refine ⟨C,hC,Q₀,?_⟩
  intro A b h k j N D hb hA hk hN hj hFit hV hBudget hHeight hDyad hD
  let X := prattCriticalSeedCutoff A h
  let V := (h:ℝ)^A
  let W := prattCriticalCappedSuffix X V
  let P (Q : ℕ) := prattGrowingTerminals Q (prattCriticalGrowingWords Q j)
  let B := ((h-k+1:ℕ):ℝ)*C^(h-k)*(V/Real.log 2)^(1/4:ℝ)
  have cover := pratt_critical_seed_set_subset_growing_top A b hb hA h k j N hk hN
    hFit hBudget hHeight D (fun s hs hsX hslog=>by
      obtain ⟨Q,hQ,hQs,hsQ⟩:=hDyad s hs hsX hslog
      exact ⟨Q,hQ,(hD Q hQ).2.1,hQs,hsQ⟩)
  calc
    _ ≤ ∑ p∈prattCriticalCandidateTopUnion D j (h-k) X V,1/(p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _=>by positivity)
    _ ≤ ∑ Q∈D, ∑ p∈prattCriticalBoundedContinuedSet (P Q) W (h-k),1/(p:ℝ) :=
      pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ Q∈D,B*((Real.log (Q:ℝ))^(-(ρ-η)*(j:ℝ))*
            (Real.exp 2*Real.log (Q:ℝ)/(j:ℝ))^j) := by
      apply Finset.sum_le_sum
      intro Q hQ
      obtain ⟨hQ0,hQ2,hAd⟩ := hD Q hQ
      exact F Q hQ0 hQ2 j hj hAd W (h-k) V hV
        (fun d _ r _ w hw=>(Finset.mem_filter.mp hw).2)
    _ = _ := by rw [Finset.mul_sum]

#print axioms pratt_critical_seed_mass_from_U_finite
end
end Pratt


