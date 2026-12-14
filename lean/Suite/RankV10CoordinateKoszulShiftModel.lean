import Suite.RankV10ActualWeightedKoszulHomotopy
namespace PPTRank
open scoped BigOperators

/-- Adding the wedge label to the Laurent exponent balances the
monomial mathematically conserved by the coordinate Koszul operator. -/
def coordKoszulShift {I : Type*} [DecidableEq I]
    (A s : Finset I) (a : I→ℤ) : I→ℤ :=
  fun i => a i+(if i∈s ∧ i∈A then 1 else 0)

def coordKoszulLowerAt {I : Type*} [DecidableEq I] (i : I) (a : I→ℤ) : I→ℤ :=
  fun j => a j-(if j=i then 1 else 0)

theorem coord_koszul_shift_delete_factor {I : Type*} [DecidableEq I]
    (A s : Finset I) (a : I→ℤ) (i : I) (his : i∈s) (hiA : i∈A) :
    coordKoszulLowerAt i (coordKoszulShift A s a)=coordKoszulShift A (s.erase i) a := by
  funext j
  by_cases h : j=i
  · subst j
    simp [coordKoszulShift,coordKoszulLowerAt,his,hiA]
  · simp [coordKoszulShift,coordKoszulLowerAt,Finset.mem_erase,h]

/-- Exact coefficients for the Koszul complex of independent coordinate
variables indexed by A, with the complementary generator slots zero. -/
def coordinateKoszulCoefficientDifferential {I R : Type*} [LinearOrder I] [CommRing R]
    (A : Finset I) (c : Finset I→(I→ℤ)→R) (s : Finset I) (a : I→ℤ) : R :=
  ∑ i∈s, if i∈A then (-1:R)^(cechPrecedingCount s i)*c (s.erase i) (coordKoszulLowerAt i a) else 0

/-- After fixing the conserved exponent, the actual coordinate generators
become the signed Čech/Koszul differential with weights 0 and 1. -/
theorem coordinate_koszul_coefficient_differential_shifted
    {I R : Type*} [LinearOrder I] [CommRing R]
    (A : Finset I) (c : Finset I→(I→ℤ)→R) (s : Finset I) (a : I→ℤ) :
    coordinateKoszulCoefficientDifferential A c s (coordKoszulShift A s a) =
      weightedKoszulDifferential (fun i => if i∈A then (1:R) else 0)
        (fun u => c u (coordKoszulShift A u a)) s := by
  unfold coordinateKoszulCoefficientDifferential weightedKoszulDifferential
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  by_cases h : i∈A
  · rw [if_pos h,if_pos h,mul_one,coord_koszul_shift_delete_factor A s a i hi h]
  · simp [h]

/-- A nonzero coordinate-Koszul coefficient below the number of genuine
coordinates supplies an active coordinate outside the subset; the
conserved exponent there is nonnegative, permitting a polynomial toggle. -/
theorem coordinate_koszul_cycle_below_genuine_generator_count_has_toggle
    {I R : Type*} [LinearOrder I] [CommRing R]
    (A s : Finset I) (a : I→ℤ) (c : Finset I→(I→ℤ)→R)
    (hs : s.card < A.card)
    (polynomial : ∀ s a, (∃ i,a i < 0) → c s a=0)
    (h : c s (coordKoszulShift A s a)≠0) :
    ∃ i,i∈A ∧ 0≤a i := by
  have hNot : ¬A⊆s := fun e => (not_le_of_gt hs) (Finset.card_le_card e)
  obtain ⟨i,hi,hni⟩ : ∃ i,i∈A ∧ i∉s := by
    by_contra h
    apply hNot
    intro i hi
    by_contra hn
    exact h ⟨i,hi,hn⟩
  refine ⟨i,hi,le_of_not_gt ?_⟩
  intro hn
  apply h (polynomial _ _ ⟨i,?_⟩)
  simpa [coordKoszulShift,hni] using hn

#print axioms coord_koszul_shift_delete_factor
#print axioms coordinate_koszul_coefficient_differential_shifted
#print axioms coordinate_koszul_cycle_below_genuine_generator_count_has_toggle
end PPTRank
