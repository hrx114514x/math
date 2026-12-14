import Suite.PrattResumeLabelModelTruncEndpoint

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Two-sided finite Cramér interval count: the accumulated endpoint error
is the actual number of retained subsets, and the other error is an explicit
factorial tail in total reciprocal mass. No distribution premise is needed. -/
theorem pratt_label_model_interval_two_sided (P : Finset ℕ) (q N d k : ℕ)
    (hP : ∀ p∈P,p.Prime) (hD : ∀ p∈P,¬p∣d) :
    let H := ((Finset.range N).filter (fun i=>∀ p∈P,¬p∣d*(q+i)+1)).card
    let L := ∏ p∈P,(1-1/(p:ℝ))
    let T := ∑ j∈(Finset.range (P.card+1)).filter (fun j=>¬j≤2*k),
        (∑ p∈P,1/(p:ℝ))^j/(j.factorial:ℝ)
    |(H:ℝ)-(N:ℝ)*L|≤(boundedSieveSubsets P (2*k+1)).card+(N:ℝ)*T := by
  dsimp only
  let H := ((Finset.range N).filter (fun i=>∀ p∈P,¬p∣d*(q+i)+1)).card
  let L := ∏ p∈P,(1-1/(p:ℝ))
  let T (K : ℕ) := ∑ j∈(Finset.range (P.card+1)).filter (fun j=>¬j≤K),
    (∑ p∈P,1/(p:ℝ))^j/(j.factorial:ℝ)
  let I (K : ℕ) := ∑ i∈Finset.range N,(prattLabelTruncatedIE P (fun p=>p∣d*(q+i)+1) K:ℝ)
  let A (K : ℕ) := truncatedBandDensity P (fun p=>(1/(p:ℝ))) K
  let E (K : ℕ) := ((boundedSieveSubsets P K).card:ℝ)
  have HI : (H:ℝ)=∑ i∈Finset.range N,if (P.filter (fun p=>p∣d*(q+i)+1))=∅ then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp [H,Finset.filter_eq_empty_iff]
  have hB : I (2*k+1)≤(H:ℝ) ∧ (H:ℝ)≤I (2*k) := by
    rw [HI]
    constructor <;> apply Finset.sum_le_sum <;> intro i hi
    · exact_mod_cast (pratt_label_ie_bracket P (fun p=>p∣d*(q+i)+1) k).1
    · exact_mod_cast (pratt_label_ie_bracket P (fun p=>p∣d*(q+i)+1) k).2
  have hE (K : ℕ) : |I K-(N:ℝ)*A K|≤E K :=
    pratt_label_model_trunc_endpoint P q N d K hP hD
  have hA (K : ℕ) : |A K-L|≤T K :=
    truncatedBandDensity_error P (fun p=>(1/(p:ℝ))) K (fun _ _=>by positivity)
  have hEm : E (2*k)≤E (2*k+1) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro V hV
    obtain ⟨h₁,h₂⟩:=(boundedSieveSubsets_mem P V (2*k)).mp hV
    exact (boundedSieveSubsets_mem P V (2*k+1)).mpr ⟨h₁,by omega⟩
  have hTm : T (2*k+1)≤T (2*k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>by positivity)
    intro j hj
    obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h₁,by omega⟩
  change |(H:ℝ)-(N:ℝ)*L|≤E (2*k+1)+(N:ℝ)*T (2*k)
  apply abs_le.mpr
  have hEl := (abs_le.mp (hE (2*k+1))).1
  have hEu := (abs_le.mp (hE (2*k))).2
  have hAl := mul_le_mul_of_nonneg_left (abs_le.mp (hA (2*k+1))).1 (show 0≤(N:ℝ) by positivity)
  have hAu := mul_le_mul_of_nonneg_left (abs_le.mp (hA (2*k))).2 (show 0≤(N:ℝ) by positivity)
  have hTl := mul_le_mul_of_nonneg_left hTm (show 0≤(N:ℝ) by positivity)
  constructor <;> nlinarith only [hB.1,hB.2,hEl,hEu,hAl,hAu,hTl,hEm]

#print axioms pratt_label_model_interval_two_sided
end
end Pratt
