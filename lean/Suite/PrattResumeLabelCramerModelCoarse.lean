import Suite.PrattResumeLabelCramerModelTwoSided
import Suite.PrattResumeLabelCramerBound
import Suite.PrattResumeAttachHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_label_finite_factorial_tail_bound (J : Finset ℕ) (s : ℝ) (K : ℕ)
    (hs : 0≤s) (hJ : ∀ j∈J,K≤j) :
    (∑ j∈J,s^j/(j.factorial:ℝ))≤Real.exp (2*s)/(2:ℝ)^K := by
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^K)).mpr
  rw [Finset.sum_mul]
  have H : (∑ j∈J,(s^j/(j.factorial:ℝ))*(2:ℝ)^K)≤
      ∑ j∈J,(2*s)^j/(j.factorial:ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ ≤ (s^j/(j.factorial:ℝ))*(2:ℝ)^j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hJ j hj)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  apply H.trans
  have HE := NormedSpace.expSeries_div_hasSum_exp ℝ (2*s)
  change _≤Real.exp (2*s)
  rw [Real.exp_eq_exp_ℝ,←HE.tsum_eq]
  exact HE.summable.sum_le_tsum J (fun _ _=>by positivity)

theorem pratt_label_bounded_subset_count (P : Finset ℕ) (R : ℝ) (K : ℕ)
    (hR : 1≤R) (hCard : (P.card:ℝ)≤R) :
    ((boundedSieveSubsets P K).card:ℝ)≤(K+1:ℕ)*R^K := by
  rw [boundedSieveSubsets_biUnion]
  have HH := Finset.card_biUnion_le (s:=Finset.range (K+1)) (t:=fun j=>P.powersetCard j)
  calc
    _ ≤ ∑ j∈Finset.range (K+1),((P.powersetCard j).card:ℝ) := by exact_mod_cast HH
    _ ≤ ∑ _j∈Finset.range (K+1),R^K := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard]
      have Hpow : (P.card:ℝ)^j≤R^j := pow_le_pow_left₀ (by positivity) hCard j
      exact (show ((P.card.choose j):ℝ)≤(P.card:ℝ)^j by exact_mod_cast Nat.choose_le_pow P.card j).trans
        (Hpow.trans (pow_le_pow_right₀ hR (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _ = _ := by simp

/-- Explicit coarse bound enough to choose logarithmic Bonferroni order in
the actual Cramér main term. No appeal to an unproved sieve is needed here. -/
theorem pratt_label_cramer_model_coarse (w : ℝ) (d q N k : ℕ) (hw : 2≤w) :
    let P := prattLabelModelPrimes w
    let B := P.filter (fun p=>p∣d)
    |(∑ i∈Finset.range N,prattLabelCramer w (d*(q+i)+1))-
      (N:ℝ)*prattLabelModelWeight B|≤Real.exp 8*(1+Real.log w)*
        ((2*k+2:ℕ)*(w+1)^(2*k+1)+(N:ℝ)*(Real.exp 2*w^2/(2:ℝ)^(2*k))) := by
  classical
  dsimp only
  let P := prattLabelModelPrimes w
  let G := P.filter (fun p=>¬p∣d)
  let J := (Finset.range (G.card+1)).filter (fun j=>¬j≤2*k)
  let M := ∑ p∈G,1/(p:ℝ)
  have hN : 2≤⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hw₀ : 0<w := by linarith
  have hN₀ : (0:ℝ)<⌊w⌋₊ := by exact_mod_cast (show 0<⌊w⌋₊ by omega)
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≤⌊w⌋₊ := by
    obtain ⟨h,q⟩:=Finset.mem_filter.mp hp
    exact ⟨q,Nat.le_of_lt_succ (Finset.mem_range.mp h)⟩
  have hG (p : ℕ) (hp : p∈G) : 0<p ∧ p≤⌊w⌋₊ :=
    ⟨(hP p (Finset.mem_filter.mp hp).1).1.pos,(hP p (Finset.mem_filter.mp hp).1).2⟩
  have HM := pratt_harmonic_multipliers_le_log G ⌊w⌋₊ 1 (by norm_num) hG
  rw [one_mul] at HM
  have hM : M≤1+Real.log w := HM.trans (add_le_add_left
    (Real.log_le_log hN₀ (Nat.floor_le hw₀.le)) 1)
  have hM0 : 0≤M := Finset.sum_nonneg (fun _ _=>by positivity)
  have hExp : Real.exp (2*M)≤Real.exp 2*w^2 := by
    calc
      _ ≤ Real.exp (2+2*Real.log w) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add,two_mul,Real.exp_add,Real.exp_log hw₀]; ring
  have hGcard : (G.card:ℝ)≤w+1 := by
    have HA := Finset.card_le_card (show G⊆Finset.range (⌊w⌋₊+1) from fun p hp=>
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).1)
    rw [Finset.card_range] at HA
    exact (show (G.card:ℝ)≤(⌊w⌋₊:ℝ)+1 by exact_mod_cast HA).trans
      (add_le_add_right (Nat.floor_le hw₀.le) _)
  have hK := pratt_label_bounded_subset_count G (w+1) (2*k+1) (by linarith) hGcard
  have hT := (pratt_label_finite_factorial_tail_bound J M (2*k) hM0 (fun j hj=>by
    have Ha := (Finset.mem_filter.mp hj).2
    omega)).trans (div_le_div_of_nonneg_right hExp (by positivity : 0≤(2:ℝ)^(2*k)))
  have hAA : prattLabelModelWeight P≤Real.exp 8*(1+Real.log w) := by
    have H := (pratt_label_cramer_bound w hw 1).2
    have H1 : prattLabelCramer w 1=prattLabelModelWeight P := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [if_neg (fun h=>(hP p hp).1.ne_one (Nat.dvd_one.mp h))]
    rwa [H1] at H
  have hAA0 : 0≤prattLabelModelWeight P :=
    pratt_label_model_prime_weight_nonneg P (fun p hp=>(hP p hp).1)
  have HH := pratt_label_cramer_model_two_sided w d q N k
  change _≤_ at HH
  exact HH.trans (mul_le_mul hAA (add_le_add hK (mul_le_mul_of_nonneg_left hT (by positivity)))
    (by positivity) (mul_nonneg (Real.exp_pos _).le (by
      have H := Real.log_nonneg (show 1≤w by linarith)
      linarith)))

#print axioms pratt_label_cramer_model_coarse
end
end Pratt
