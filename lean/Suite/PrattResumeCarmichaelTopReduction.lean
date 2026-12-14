import Suite.PrattResumeCarmichaelActualExceptionalBound

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1650000

theorem cutoffHighChild_bounds {Y p q : ℕ} (hY : Y≤p)
    (h : Relation.ReflTransGen (cutoffHighChild Y) p q) : Y≤q ∧ q≤p := by
  induction h with
  | refl => exact ⟨hY,le_rfl⟩
  | tail h₁ h₂ ih =>
    exact ⟨h₂.1,((child_lt h₂.2).le).trans ih.2⟩

def cutoffCarmichaelIntegerBad (Y J X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun n=>J+1+Nat.log 2 (Y^2) < groupCarmichaelDepth n)

/-- Exact conversion of the two top-prime endpoint covers to the actual
number of integers of excessive group-exponent depth. The analytic
propagation estimates can be applied separately to the two covers. -/
theorem cutoffCarmichael_integer_reduction (Y J X : ℕ) (hY : 3≤Y) (Top : Finset ℕ)
    (htop : ∀ p∈Top,0<p)
    (hCover : ∀ p, p.Prime → Y≤p → p≤X →
      (J≤cutoffHeight Y p ∨ ∃ r∈cutoffPowerBadParentPrimes Y X,
        Relation.ReflTransGen (cutoffHighChild Y) p r) → p∈Top) :
    ((cutoffCarmichaelIntegerBad Y J X).card:ℝ)≤
      (X:ℝ)*((1/((Y:ℝ)-1)+1/(Y:ℝ))+(∑ p∈Top,1/(p:ℝ))) := by
  classical
  let D (p : ℕ) := (Finset.Icc 1 X).filter (fun n=>p∣n)
  have hSubset : cutoffCarmichaelIntegerBad Y J X ⊆
      cutoffPowerBadInitial Y X ∪ Top.biUnion D := by
    intro n hn
    obtain ⟨hN,hDepth⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0,hnX⟩ := Finset.mem_Icc.mp hN
    by_cases hB : cutoffPowerBad Y n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,hB⟩)
    · apply Finset.mem_union_right
      by_contra ht
      have hf (p : ℕ) (hp : p∈n.primeFactors) : p∉Top := by
        intro hpT
        have H := Nat.dvd_of_mem_primeFactors hp
        exact ht (Finset.mem_biUnion.mpr ⟨p,hpT,Finset.mem_filter.mpr ⟨hN,H⟩⟩)
      have hX (p : ℕ) (hp : p∈n.primeFactors) : p≤X :=
        (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)).trans hnX
      have hH (p : ℕ) (hp : p∈n.primeFactors) (hy : Y≤p) : cutoffHeight Y p<J := by
        by_contra! h
        exact hf p hp (hCover p (Nat.prime_of_mem_primeFactors hp) hy (hX p hp) (Or.inl h))
      have hD (p : ℕ) (hp : p∈n.primeFactors) (hy : Y≤p)
          (r : ℕ) (hr : Relation.ReflTransGen (cutoffHighChild Y) p r) :
          cutoffPowerClean Y (r-1) := by
        obtain ⟨hrY,hrp⟩ := cutoffHighChild_bounds hy hr
        apply (cutoff_power_clean_iff_not_bad Y (r-1) (by omega)).mpr
        intro hbad
        have hrP : r.Prime := by
          cases hr with
          | refl => exact Nat.prime_of_mem_primeFactors hp
          | tail _ edge => exact child_prime edge.2
        have hx : r≤X := hrp.trans (hX p hp)
        have hBadParent : r∈cutoffPowerBadParentPrimes Y X :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrY,hx⟩,hrP,hbad⟩
        exact hf p hp (hCover p (Nat.prime_of_mem_primeFactors hp) hy (hX p hp)
          (Or.inr ⟨r,hBadParent,hr⟩))
      exact (not_lt_of_ge (groupCarmichaelDepth_clean_integer Y J n hY hn0
        ((cutoff_power_clean_iff_not_bad Y n hn0).mpr hB) hH hD)) hDepth
  have hTop : ((Top.biUnion D).card:ℝ) ≤ (X:ℝ)*∑ p∈Top,1/(p:ℝ) := by
    calc
      _ ≤ ∑ p∈Top,((D p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le (s:=Top) (t:=D)
      _ ≤ ∑ p∈Top,(X:ℝ)*(1/(p:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (pratt_card_positive_multiples_le X p (htop p hp)).trans_eq (by ring)
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ ≤ ((cutoffPowerBadInitial Y X).card:ℝ)+((Top.biUnion D).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hSubset).trans (Finset.card_union_le _ _)
    _ ≤ (X:ℝ)*(1/((Y:ℝ)-1)+1/(Y:ℝ))+(X:ℝ)*∑ p∈Top,1/(p:ℝ) :=
      add_le_add (cutoffPowerBadInitial_card Y X (by omega)) hTop
    _ = _ := by ring

#print axioms cutoffCarmichael_integer_reduction
end
end Pratt
