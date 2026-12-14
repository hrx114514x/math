import Suite.PrattV40QuantitativeSourceCarmichaelProperPowerDepth
import Suite.PrattResumeCarmichaelActualExceptionalBound

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_bad_proper_power_to_cutoff_bad (Y n : ℕ) (hn : 0<n)
    (H : ¬sourceNoLargeProperPower (Y^2) n) :
    Pratt.cutoffPowerBad Y n := by
  unfold sourceNoLargeProperPower at H
  push_neg at H
  obtain ⟨q,hq,hE,hPow⟩:=H
  have hp := Nat.prime_of_mem_primeFactors hq
  have hD := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl (n.factorization q))
  refine ⟨q,n.factorization q,hp,by omega,hD,?_⟩
  by_cases hYq : Y≤q
  · exact Or.inl ⟨hYq,hE⟩
  · exact Or.inr ⟨lt_of_not_ge hYq,hPow.le⟩

def sourcePowerBadInitial (W X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>¬sourceNoLargeProperPower W n)

def sourcePowerBadParent (W X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun r=>r.Prime ∧ ¬sourceNoLargeProperPower W (r-1))

theorem source_excessive_power_initial_mass (Y X : ℕ) (hY : 2≤Y) :
    ((sourcePowerBadInitial (Y^2) X).card:ℝ)≤
      (X:ℝ)*(1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  have hSub : sourcePowerBadInitial (Y^2) X⊆Pratt.cutoffPowerBadInitial Y X := by
    intro n hn
    obtain ⟨hI,hB⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hI,source_bad_proper_power_to_cutoff_bad Y n (Finset.mem_Icc.mp hI).1 hB⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (Pratt.cutoffPowerBadInitial_card Y X hY)

theorem source_excessive_power_parent_mass (Y X : ℕ) (hY : 2≤Y) (hX : 0<X) :
    (∑ r∈sourcePowerBadParent (Y^2) X,1/(r:ℝ))≤
      (1+Real.log (X:ℝ))*(1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  have hSub : sourcePowerBadParent (Y^2) X⊆Pratt.cutoffPowerBadParentPrimes Y X := by
    intro r hr
    obtain ⟨hI,hPrime,hB⟩:=Finset.mem_filter.mp hr
    have hr2 := (Finset.mem_Icc.mp hI).1
    have hpos : 0<r-1 := by omega
    have HR : Y≤r := by
      have hBB := hB
      unfold sourceNoLargeProperPower at hBB
      push_neg at hBB
      obtain ⟨q,hq,hE,hP⟩:=hBB
      have hp := Nat.prime_of_mem_primeFactors hq
      have hD := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (le_refl ((r-1).factorization q))
      have hLe := Nat.le_of_dvd hpos hD
      have hY2 : Y≤Y^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨HR,(Finset.mem_Icc.mp hI).2⟩,
      hPrime,source_bad_proper_power_to_cutoff_bad Y (r-1) hpos hB⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)).trans
    (Pratt.cutoffPowerBadParentPrimes_mass Y X hY hX)

#print axioms source_excessive_power_initial_mass
#print axioms source_excessive_power_parent_mass
end
end QuantitativePratt
