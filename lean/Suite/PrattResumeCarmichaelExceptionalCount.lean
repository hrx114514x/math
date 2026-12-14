import Suite.PrattResumeCarmichaelCleanDepth
import Suite.PrattResumeDivisorHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_card_positive_multiples_le (X d : ℕ) (hd : 0<d) :
    (((Finset.Icc 1 X).filter (fun n => d∣n)).card:ℝ) ≤ (X:ℝ)/d := by
  classical
  let S := (Finset.Icc 1 X).filter (fun n=>d∣n)
  have hInj : Set.InjOn (fun n : ℕ=>n/d) (S:Set ℕ) := by
    intro a ha b hb hab
    have h₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
    have h₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
    exact h₁.symm.trans ((congrArg (d*·) hab).trans h₂)
  have hSub : S.image (fun n=>n/d) ⊆ Finset.Icc 1 (X/d) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hN,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hnX⟩ := Finset.mem_Icc.mp hN
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hD) hd,Nat.div_le_div_right hnX⟩
  have hC : S.card≤X/d := by
    have H := Finset.card_le_card hSub
    rwa [Finset.card_image_of_injOn hInj,Nat.card_Icc,Nat.add_sub_cancel] at H
  have hM : d*(X/d)≤X := Nat.mul_comm d _ ▸ Nat.div_mul_le_self X d
  change (S.card:ℝ) ≤ _
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast (Nat.mul_comm d S.card ▸ ((Nat.mul_le_mul_left d hC).trans hM))

theorem pratt_shifted_harmonic_multiples (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    (∑ r∈(Finset.Icc 2 X).filter (fun r => d∣r-1),1/(r:ℝ)) ≤
      (1+Real.log (X:ℝ))/(d:ℝ) := by
  classical
  let S := (Finset.Icc 2 X).filter (fun r=>d∣r-1)
  let T := S.image (fun r=>r-1)
  have hInj : Set.InjOn (fun r : ℕ=>r-1) (S:Set ℕ) := by
    intro a ha b hb hab
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    change a-1=b-1 at hab
    omega
  have hSub : T⊆(Finset.Icc 1 X).filter (fun m=>d∣m) := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hR,hD⟩ := Finset.mem_filter.mp hr
    obtain ⟨h2,hU⟩ := Finset.mem_Icc.mp hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hD⟩
  change (∑ r∈S,1/(r:ℝ))≤_
  calc
    _ ≤ ∑ r∈S,1/((r-1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<r-1 by omega)) (by exact_mod_cast Nat.sub_le r 1)
    _ = ∑ m∈T,1/(m:ℝ) := by rw [Finset.sum_image hInj]
    _ ≤ ∑ m∈(Finset.Icc 1 X).filter (fun m=>d∣m),1/(m:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _=>by positivity)
    _ ≤ _ := pratt_harmonic_multiples X d hX hd

/-- The two classes from the manuscript, stated in terms of actual divisibility
and not in terms of where the factor happens to occur in an algorithm. -/
def cutoffPowerBad (Y n : ℕ) : Prop :=
  ∃ q k : ℕ, q.Prime ∧ 0<k ∧ q^k∣n ∧
    ((Y≤q ∧ 2≤k) ∨ (q<Y ∧ Y^2≤q^k))

theorem cutoff_power_clean_iff_not_bad (Y n : ℕ) (hn : 0<n) :
    cutoffPowerClean Y n ↔ ¬cutoffPowerBad Y n := by
  classical
  constructor
  · intro H
    rintro ⟨q,k,hprime,hk,hd,hbad⟩
    have hK := (hprime.pow_dvd_iff_le_factorization hn.ne').mp hd
    have hc : q∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hprime, (dvd_pow_self _ hk.ne').trans hd,hn.ne'⟩
    obtain ⟨hHigh,hLow⟩ := H q hc
    rcases hbad with ⟨hq,h₂⟩|⟨hq,hh⟩
    · have H₁ := hHigh hq
      omega
    · have H₁ := hLow hq
      have H₂ := Nat.pow_le_pow_right hprime.pos hK
      omega
  · intro H q hq
    have p := Nat.prime_of_mem_primeFactors hq
    have hk : 0<n.factorization q := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hd : q^n.factorization q∣n := (p.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    constructor
    · intro hHigh
      by_contra h
      exact H ⟨q,n.factorization q,p,hk,hd,Or.inl ⟨hHigh,by omega⟩⟩
    · intro hLow
      by_contra! h
      exact H ⟨q,n.factorization q,p,hk,hd,Or.inr ⟨hLow,h⟩⟩

#print axioms pratt_card_positive_multiples_le
#print axioms pratt_shifted_harmonic_multiples
#print axioms cutoff_power_clean_iff_not_bad
end
end Pratt
