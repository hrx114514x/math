import Suite.PrattV14ElementarySymmetricBound
import Suite.PrattV14FrequencyCongruence
import Mathlib.Order.Interval.Finset.Nat

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def primeAmplificationBad (P : Finset ℕ) (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => k≤(P.filter (fun p=>p∣n)).card)

theorem positive_divisible_interval_card_le (N d : ℕ) (hd : 0<d) :
    ((Finset.Icc 1 N).filter (fun n=>d∣n)).card≤N/d := by
  let U := (Finset.Icc 1 N).filter (fun n=>d∣n)
  let f (n : ℕ) := n/d
  have hInj : Set.InjOn f (↑U : Set ℕ) := by
    intro m hm n hn H
    have hm' := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    change m/d=n/d at H
    rw [H,hn'] at hm'
    exact hm'.symm
  have hSub : U.image f ⊆ Finset.Icc 1 (N/d) := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hb,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hb
    have hL : d≤n := Nat.le_of_dvd (by omega) hdiv
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using hL),
      Nat.div_le_div_right h₂⟩
  have H := Finset.card_le_card hSub
  rwa [Finset.card_image_of_injOn hInj,Nat.card_Icc, Nat.add_sub_cancel] at H

/-- Exact finite union bound in the Pratt iteration seed amplification:
    many distinct prime factors from a bounded reciprocal-mass set are
    rare with the full k! gain. This avoids any independence assumption
    on integer divisibility and uses only true products of distinct primes. -/
theorem primeAmplification_exact (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (N k : ℕ) :
    ((primeAmplificationBad P N k).card:ℝ) ≤
      (N:ℝ)*(∑ p∈P,1/(p:ℝ))^k/(k.factorial:ℝ) := by
  classical
  let U (S : Finset ℕ) := (Finset.Icc 1 N).filter (fun n=> (∏ p∈S,p)∣n)
  have HC : primeAmplificationBad P N k ⊆ (P.powersetCard k).biUnion U := by
    intro n hn
    obtain ⟨hnI,hnS⟩ := Finset.mem_filter.mp hn
    obtain ⟨S,hS⟩ := Finset.powersetCard_nonempty.mpr hnS
    obtain ⟨Hsub,Hsize⟩ := Finset.mem_powersetCard.mp hS
    have hsub : S⊆P := Hsub.trans (Finset.filter_subset _ _)
    have hDP : (∏ p∈S,p)∣n := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p (hsub hp)) (hP q (hsub hq))).mpr hpq)
      · exact fun p hp => (Finset.mem_filter.mp (Hsub hp)).2
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨hsub,Hsize⟩,
      Finset.mem_filter.mpr ⟨hnI,hDP⟩⟩
  have Hcount : (primeAmplificationBad P N k).card ≤ ∑ S∈P.powersetCard k,(U S).card :=
    (Finset.card_le_card HC).trans Finset.card_biUnion_le
  have HX : ((primeAmplificationBad P N k).card:ℝ) ≤ (N:ℝ)*
      finiteESymm P (fun p => 1/(p:ℝ)) k := by
    calc
      _ ≤ ∑ S∈P.powersetCard k,((U S).card:ℝ) := by exact_mod_cast Hcount
      _ ≤ ∑ S∈P.powersetCard k,(N:ℝ)*(∏ p∈S,1/(p:ℝ)) := by
        apply Finset.sum_le_sum
        intro S hS
        have Hsub := (Finset.mem_powersetCard.mp hS).1
        let d := ∏ p∈S,p
        have hD : 0<d := Finset.prod_pos (fun p hp=>(hP p (Hsub hp)).pos)
        have hD' : 0<(d:ℝ) := by exact_mod_cast hD
        calc
          _ ≤ ((N/d:ℕ):ℝ) := by exact_mod_cast positive_divisible_interval_card_le N d hD
          _ ≤ (N:ℝ)/(d:ℝ) := (le_div_iff₀ hD').mpr (by exact_mod_cast Nat.div_mul_le_self N d)
          _ = _ := by 
            rw [div_eq_mul_inv]
            congr 1
            simp [one_div, ← Finset.prod_inv_distrib,d, Nat.cast_prod]
      _ = _ := by rw [finiteESymm,Finset.mul_sum]
  apply HX.trans
  have hW (p : ℕ) (_ : p∈P) : 0≤1/(p:ℝ) := by positivity
  have H := finiteESymm_factorial_le_pow P (fun p => 1/(p:ℝ)) hW k
  have hK : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have H' : finiteESymm P (fun p=>1/(p:ℝ)) k ≤ (∑ p∈P,1/(p:ℝ))^k/(k.factorial:ℝ) := by
    apply (le_div_iff₀ hK).mpr
    rw [mul_comm]
    exact H
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left H' (by positivity)

#print axioms positive_divisible_interval_card_le
#print axioms primeAmplification_exact
end
end Pratt
