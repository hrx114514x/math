import Suite.PrattResumeLabelUnmarkedBaseDensity

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem pratt_label_prime_base_density_omissions_card (j : ℕ) (z : ℝ) (d : ℕ) (hd : 0<d)
    (hCard : d.primeFactors.card≤j) :
    prattLabelPrimeBaseDensity z d≤((2:ℝ)^(j+1))*(∏ p∈cutoffPrimes ⌊z⌋₊,(1-1/(p:ℝ))) := by
  let P := cutoffPrimes ⌊z⌋₊
  let G := P.filter (fun p=>3≤p ∧ ¬p∣d)
  let B := P.filter (fun p=>¬(3≤p ∧ ¬p∣d))
  let f (p : ℕ) : ℝ := (1-1/(p:ℝ))
  have hB : B⊆insert 2 d.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpN⟩:=Finset.mem_filter.mp hp
    have HP := (Finset.mem_filter.mp hpP).2
    by_cases hp₂ : p=2
    · subst p; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have h₃ : 3≤p := by have := HP.two_le; omega
      have hD : p∣d := by by_contra h; exact hpN ⟨h₃,h⟩
      exact Nat.mem_primeFactors.mpr ⟨HP,hD,hd.ne'⟩
  have hBc : B.card≤j+1 := (Finset.card_le_card hB).trans
    ((Finset.card_insert_le _ _).trans (by omega))
  have hLocal (p : ℕ) (hp : p∈P) : 1/2≤f p := by
    have H : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have H₁ : 1/(p:ℝ)≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) H
    unfold f
    linarith only [H₁]
  have hBad : ((1/2:ℝ)^(j+1))≤∏ p∈B,f p := by
    calc
      _ ≤ (1/2:ℝ)^B.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hBc
      _ = ∏ _p∈B,(1/2:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _=>by norm_num)
        (fun p hp=>hLocal p (Finset.mem_filter.mp hp).1)
  have hG : 0≤∏ p∈G,f p := Finset.prod_nonneg (fun p hp=>
    (by norm_num : (0:ℝ)≤1/2).trans (hLocal p (Finset.mem_filter.mp hp).1))
  have HH := mul_le_mul_of_nonneg_left hBad hG
  change (∏ p∈G,f p)≤((2:ℝ)^(j+1))*(∏ p∈P,f p)
  have Hmul : (∏ p∈G,f p)*(∏ p∈B,f p)=∏ p∈P,f p :=
    Finset.prod_filter_mul_prod_filter_not P (fun p=>3≤p ∧ ¬p∣d) f
  rw [Hmul] at HH
  have H0 : ((1/2:ℝ)^(j+1))*((2:ℝ)^(j+1))=1 := by rw [←mul_pow]; norm_num
  calc
    _ = ((∏ p∈G,f p)*((1/2:ℝ)^(j+1)))*((2:ℝ)^(j+1)) := by rw [mul_assoc,H0,mul_one]
    _ ≤ (∏ p∈P,f p)*((2:ℝ)^(j+1)) := mul_le_mul_of_nonneg_right HH (by positivity)
    _ = _ := mul_comm _ _

theorem pratt_label_unmarked_prime_base_card (j : ℕ) (z : ℝ) (d : ℕ) (hz : 2≤z) (hd : 0<d)
    (hCard : d.primeFactors.card≤j) :
    prattLabelPrimeBaseDensity z d≤((2:ℝ)^(j+1))/Real.log z := by
  have hz₀ : 0<z := by linarith
  have hN : 0<⌊z⌋₊ := by
    change (1:ℕ)≤⌊z⌋₊
    apply Nat.le_floor
    push_cast
    linarith
  have H := pratt_complete_prime_density_upper ⌊z⌋₊ hN
  have hLog : Real.log z≤Real.log ((⌊z⌋₊+1:ℕ):ℝ) := by
    apply Real.log_le_log hz₀
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one z).le
  refine (pratt_label_prime_base_density_omissions_card j z d hd hCard).trans ?_
  have H' : (∏ p∈cutoffPrimes ⌊z⌋₊,(1-1/(p:ℝ)))≤1/Real.log z := by
    have Hh : (∏ p∈cutoffPrimes ⌊z⌋₊,(1-1/(p:ℝ)))≤1/Real.log ((⌊z⌋₊+1:ℕ):ℝ) := by
      simpa only [one_div] using H
    exact Hh.trans (div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith)) hLog)
  exact (mul_le_mul_of_nonneg_left H' (by positivity)).trans_eq (by ring)

theorem pratt_label_unmarked_model_base_card (j : ℕ) (w : ℝ) (d : ℕ) (hd : 0<d)
    (hCard : d.primeFactors.card≤j) :
    prattLabelModelWeight (prattLabelModelPrimes w)*prattLabelPrimeBaseDensity w d≤((2:ℝ)^(j+1)) := by
  let P := prattLabelModelPrimes w
  have hP : ∀ p∈P,p.Prime := fun p hp=>(Finset.mem_filter.mp hp).2
  have Hp : (P.filter (fun p=>p∣1))=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hpP,hD⟩:=Finset.mem_filter.mp hp
    exact (hP p hpP).ne_one (Nat.dvd_one.mp hD)
  have Ha : P.filter (fun p=>¬p∣1)=P := by
    exact Finset.filter_true_of_mem (fun p hp H=>(hP p hp).ne_one (Nat.dvd_one.mp H))
  have HC := pratt_label_model_weight_cancellation P 1 hP
  rw [Hp,Ha] at HC
  change prattLabelModelWeight P*(∏ p∈P,(1-1/(p:ℝ)))=1 at HC
  have HB := mul_le_mul_of_nonneg_left (pratt_label_prime_base_density_omissions_card j w d hd hCard)
    (pratt_label_model_prime_weight_nonneg P hP)
  change prattLabelModelWeight P*prattLabelPrimeBaseDensity w d≤
    prattLabelModelWeight P*(((2:ℝ)^(j+1))*(∏ p∈P,(1-1/(p:ℝ)))) at HB
  rwa [show prattLabelModelWeight P*(((2:ℝ)^(j+1))*(∏ p∈P,(1-1/(p:ℝ))))=
    ((2:ℝ)^(j+1))*(prattLabelModelWeight P*(∏ p∈P,(1-1/(p:ℝ)))) by ring,HC,mul_one] at HB

#print axioms pratt_label_unmarked_prime_base_card
#print axioms pratt_label_unmarked_model_base_card
end
end Pratt
