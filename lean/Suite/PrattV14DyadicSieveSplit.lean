import Suite.PrattV14ActualSmallModes
import Suite.PrattV14HighModesActualSupport
import Suite.PrattV14SieveDyadicPrimeBound
import Suite.PrattV14SieveActualDensity

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000
variable {I : Type*} [Fintype I] [DecidableEq I]

def actualSieveNonconstantConductors (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range (Z+1)).filter (fun r=>1<r)).filter
    (fun r=>∃ u : UpperSieveChoices B K,r∣upperSieveDenominator u)

def actualSieveSmallConductors (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) (U : ℝ) : Finset ℕ :=
  (actualSieveNonconstantConductors B K Z).filter (fun r=>(r:ℝ)<U^2)

theorem actualSieveNonconstantConductors_mem {B : I→Finset ℕ} {K : I→ℕ} {Z r : ℕ} :
    r∈actualSieveNonconstantConductors B K Z ↔ r≤Z ∧ 1<r ∧
      ∃ u : UpperSieveChoices B K,r∣upperSieveDenominator u := by
  classical
  unfold actualSieveNonconstantConductors
  simp [Nat.lt_succ_iff, and_assoc]

theorem actualHighConductors_eq_filter_nonconstant (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ)
    (U : ℝ) (hU : 1<U) :
    actualHighConductors B K Z U =
      (actualSieveNonconstantConductors B K Z).filter (fun r : ℕ=>¬ ((r:ℝ)<U^2)) := by
  classical
  ext r
  unfold actualHighConductors
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    actualSieveNonconstantConductors_mem,not_lt]
  constructor
  · rintro ⟨hZ,hU',hu⟩
    have H : 1<(r:ℝ) := (show 1<U^2 by nlinarith).trans_le hU'
    exact ⟨⟨hZ,by exact_mod_cast H,hu⟩,hU'⟩
  · rintro ⟨⟨hZ,_,hu⟩,hU'⟩
    exact ⟨hZ,hU',hu⟩

theorem actualSieve_nonconstant_split (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ)
    (U : ℝ) (hU : 1<U) (M : Finset ℕ) (q : ℕ) :
    (∑ r∈(Finset.range (Z+1)).filter (fun r=>1<r),
      sieveConductorCoefficient (B:=B) (K:=K) r*sievePrimitiveFourier M q r) =
      (∑ r∈actualSieveSmallConductors B K Z U,
        sieveConductorCoefficient (B:=B) (K:=K) r*sievePrimitiveFourier M q r) +
      (∑ r∈actualHighConductors B K Z U,
        sieveConductorCoefficient (B:=B) (K:=K) r*sievePrimitiveFourier M q r) := by
  classical
  rw [actualHighConductors_eq_filter_nonconstant B K Z U hU]
  unfold actualSieveSmallConductors
  rw [Finset.sum_filter_add_sum_filter_not]
  symm
  apply Finset.sum_subset
  · unfold actualSieveNonconstantConductors
    exact Finset.filter_subset _ _
  · intro r hr hn
    have hd (u : UpperSieveChoices B K) : ¬r∣upperSieveDenominator u := by
      intro hh
      exact hn (Finset.mem_filter.mpr ⟨hr,u,hh⟩)
    rw [sieveConductorCoefficient_zero_of_no_divisor r hd,zero_mul]

theorem actualHighConductors_squarefree (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) (U : ℝ)
    (hP : ∀ i p,p∈B i→p.Prime) (r : ℕ) (hr : r∈actualHighConductors B K Z U) :
    Squarefree r := by
  obtain ⟨_,_,u,hd⟩ := Finset.mem_filter.mp hr
  exact (upperSieveDenominator_squarefree hP u).squarefree_of_dvd hd

theorem actualSieveSmallConductors_support (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) (U : ℝ)
    (hP : ∀ i p,p∈B i→p.Prime) (r : ℕ) (hr : r∈actualSieveSmallConductors B K Z U) :
    Squarefree r ∧ 1<r ∧ r≤Z ∧ r≤⌈U^2⌉₊ := by
  obtain ⟨hrA,hU⟩ := Finset.mem_filter.mp hr
  obtain ⟨hZ,h1,u,hd⟩ := actualSieveNonconstantConductors_mem.mp hrA
  exact ⟨(upperSieveDenominator_squarefree hP u).squarefree_of_dvd hd,h1,hZ,
    by exact_mod_cast hU.le.trans (Nat.le_ceil (U^2))⟩

#print axioms actualSieve_nonconstant_split
#print axioms actualSieveSmallConductors_support
end
end Pratt
