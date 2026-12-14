import Suite.PrattResumeLabelRepeatedPrimeSquare

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- The uniform O(X) centered forcing estimate immediately
    preceding the variance bootstrap in labels.tex. This is an actual
    prime average, obtained from an integer second-moment bound. -/
theorem pratt_label_centered_forcing_square_bound (A : ℝ) (hA : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ (X : ℕ) (g : ℕ→ℝ) (c : ℝ),
      (∀ p,p.Prime→|g p|≤1) → |c|≤A →
      ∑ p∈(Finset.Icc 2 X).filter Nat.Prime,(g p-c*prattLabelLogLoss p)^2 ≤ C*(X:ℝ) := by
  classical
  obtain ⟨K,hK,HK⟩:=pratt_repeated_prime_log_square_bound
  let D := 2*(1+A)^2
  have hD : 0≤D := by positivity
  refine ⟨D*(1+K),by positivity,fun X g c hg hc=>?_⟩
  let P := (Finset.Icc 2 X).filter Nat.Prime
  let N := Finset.Icc 1 X
  let R := prattRepeatedPrimeLog
  let I := P.image (fun p=>p-1)
  have hP (p : ℕ) (hp : p∈P) := Finset.mem_filter.mp hp
  have hI : I⊆N := by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨h₂,hX⟩:=Finset.mem_Icc.mp (hP p hp).1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have Hsum :
      ∑ p∈P,(1+(R (p-1))^2) ≤ ∑ n∈N,(1+(R n)^2) := by
    have Hinj : ∀ a∈P,∀ b∈P,a-1=b-1→a=b := by
      intro a ha b hb E
      have A := (Finset.mem_Icc.mp (hP a ha).1).1
      have B := (Finset.mem_Icc.mp (hP b hb).1).1
      omega
    have HA : (∑ n∈I,(1+(R n)^2)) = ∑ p∈P,(1+(R (p-1))^2) :=
      Finset.sum_image (f:=fun n=>1+(R n)^2) Hinj
    rw [←HA]
    exact Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>by positivity)
  have hℓ₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have HP (p : ℕ) (hp : p∈P) : (g p-c*prattLabelLogLoss p)^2≤D*(1+(R (p-1))^2) := by
    obtain ⟨HL₀,HL⟩:=pratt_label_log_loss_envelope p (hP p hp).2
    have HR : 0≤R (p-1) := by
      unfold R prattRepeatedPrimeLog
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le))
    have HL' : prattLabelLogLoss p≤1+R (p-1) := by linarith only [HL,hℓ₂]
    have HE : |g p-c*prattLabelLogLoss p|≤(1+A)*(1+R (p-1)) := calc
      _ ≤ |g p|+|c*prattLabelLogLoss p| := abs_sub _ _
      _ = |g p|+|c| * prattLabelLogLoss p := by rw [abs_mul,abs_of_nonneg HL₀]
      _ ≤ 1+A*(1+R (p-1)) := add_le_add (hg p (hP p hp).2)
        (mul_le_mul hc HL' HL₀ hA)
      _ ≤ _ := by nlinarith only [HR]
    have HH := pow_le_pow_left₀ (abs_nonneg (g p-c*prattLabelLogLoss p)) HE 2
    rw [sq_abs,mul_pow] at HH
    have HI : (1+R (p-1))^2≤2*(1+(R (p-1))^2) := by nlinarith only [sq_nonneg (R (p-1)-1)]
    exact HH.trans ((mul_le_mul_of_nonneg_left HI (sq_nonneg (1+A))).trans_eq (by unfold D; ring))
  change (∑ p∈P,_) ≤ _
  calc
    _ ≤ ∑ p∈P,D*(1+(R (p-1))^2) := Finset.sum_le_sum HP
    _ = D*(∑ p∈P,(1+(R (p-1))^2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ D*(∑ n∈N,(1+(R n)^2)) := mul_le_mul_of_nonneg_left Hsum hD
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left _ hD) (show D*((1+K)*(X:ℝ))= D*(1+K)*(X:ℝ) by ring).le
      rw [Finset.sum_add_distrib]
      have HN : (N.card:ℝ)≤X := by
        unfold N
        rw [Nat.card_Icc]
        exact_mod_cast (show X+1-1≤X by omega)
      have HC := add_le_add HN (HK X)
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,add_mul,one_mul] using HC

#print axioms pratt_label_centered_forcing_square_bound
end
end Pratt
