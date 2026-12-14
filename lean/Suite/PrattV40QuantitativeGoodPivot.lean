import Suite.PrattV40QuantitativePrimeTimeGate

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- True single-interval good-pivot gate directly from the manuscript's
centered residue tests and same-prime two-time bound. The inputs
are actual one- and two-event masses, not an assumed second moment. -/
theorem good_pivot_residue_tests_gate {Ω P J : Type*} (W G A : Finset Ω)
    (S : Finset P) (T : Finset J) (ρ : Ω → ℝ) (z : Ω → P × J → ℝ)
    (p : P → ℕ) (n c1 : ℝ) (hn : 0 < n) (hc1 : 0 ≤ c1)
    (hp : ∀ u ∈ S, n ≤ p u ∧ (p u : ℝ) ≤ 2*n)
    (hρ : ∀ x ∈ W, 0 ≤ ρ x)
    (hz : ∀ x ∈ W, ∀ i ∈ S.product T, z x i = 0 ∨ z x i = 1)
    (hTot : (∑ x ∈ W, ρ x) = 1) (hAG : A ⊆ G) (hGW : G ⊆ W)
    (hAvoid : ∀ x ∈ A, ∀ i ∈ S.product T, z x i = 0)
    (hlo : n/8 ≤ (S.card:ℝ) * T.card) (hhi : (S.card:ℝ)*T.card ≤ 2*n)
    (hSameTotal : (S.card:ℝ)*(T.card:ℝ)^2*c1 ≤ 1)
    (hSame : ∀ i ∈ S.product T, ∀ j ∈ S.product T, i ≠ j → i.1 = j.1 →
      (∑ x ∈ W, ρ x*z x i*z x j) ≤ c1)
    (hSingle : ∀ i ∈ S.product T,
      |(∑ x ∈ W, ρ x*z x i)-(∑ x ∈ G, ρ x)*(1/(p i.1:ℝ))| ≤ (1/(p i.1:ℝ))/4)
    (hCross : ∀ i ∈ S.product T, ∀ j ∈ S.product T, i.1 ≠ j.1 →
      |(∑ x ∈ W, ρ x*z x i*z x j) -(1/(p j.1:ℝ))*(∑ x ∈ W, ρ x*z x i) -
          (1/(p i.1:ℝ))*(∑ x ∈ W, ρ x*z x j) +
          (∑ x ∈ G, ρ x)*(1/(p i.1:ℝ))*(1/(p j.1:ℝ))| ≤
        (1/(p i.1:ℝ))*(1/(p j.1:ℝ))) :
    (∑ x ∈ A, ρ x) ≤ 1-1/65536 := by
  let m := ∑ x ∈ G, ρ x
  have hm : m ≤ 1 := by
    rw [← hTot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGW (fun x h _ => hρ x h)
  have hp0 (i : P × J) (hi : i ∈ S.product T) : (0:ℝ) < p i.1 :=
    hn.trans_le (hp i.1 (Finset.mem_product.mp hi).1).1
  have hu (i : P × J) (hi : i ∈ S.product T) :
      (1:ℝ)/(2*n) ≤ 1/(p i.1:ℝ) ∧ (1:ℝ)/(p i.1:ℝ) ≤ 1/n := by
    obtain ⟨h1,h2⟩ := hp i.1 (Finset.mem_product.mp hi).1
    exact ⟨one_div_le_one_div_of_le (hp0 i hi) h2, one_div_le_one_div_of_le hn h1⟩
  apply prime_time_light_continuation_gate W G A S T ρ z n c1 hn hc1 hρ
    (fun x hx i hi => (hz x hx i hi).elim (fun h => h.symm ▸ (by norm_num : (0:ℝ) ≤ 0))
        (fun h => h.symm ▸ zero_le_one)) hTot hAG hGW hAvoid hlo hhi hSameTotal
  intro h
  have hsingle' (i : P × J) (hi : i ∈ S.product T) :=
    good_residue_single_bounds (1/(p i.1:ℝ)) m (∑ x ∈ W, ρ x*z x i)
      (by have H := hp0 i hi; positivity) h hm (hSingle i hi)
  refine ⟨?_,?_,hSame,?_⟩
  · intro i hi
    apply le_trans _ (hsingle' i hi).1
    calc
      _ = ((1:ℝ)/(2*n))/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hu i hi).1 (by norm_num)
  · intro i hi
    have diag : (∑ x ∈ W, ρ x*z x i*z x i) = ∑ x ∈ W, ρ x*z x i := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases hz x hx i hi with h | h <;> simp [h]
    rw [diag]
    apply (hsingle' i hi).2.trans
    have H := mul_le_mul_of_nonneg_left (hu i hi).2 (show (0:ℝ) ≤ 5/4 by norm_num)
    convert H using 1 <;> ring
  · intro i hi j hj hij
    have H := good_residue_pair_bound (1/(p i.1:ℝ)) (1/(p j.1:ℝ)) m
      (∑ x ∈ W, ρ x*z x i) (∑ x ∈ W, ρ x*z x j) (∑ x ∈ W, ρ x*z x i*z x j)
      (by have H := hp0 i hi; positivity) (by have H := hp0 j hj; positivity)
      hm (hSingle i hi) (hSingle j hj) (hCross i hi j hj hij)
    apply H.trans
    have hp := mul_le_mul (hu i hi).2 (hu j hj).2 (by have H := hp0 j hj; positivity)
      (by positivity : (0:ℝ) ≤ 1/n)
    convert mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤3 by norm_num) using 1 <;> ring

#print axioms good_pivot_residue_tests_gate
end
end QuantitativePratt
