import Suite.RankV10ActualWeightedKoszulHomotopy
import Mathlib.RingTheory.Ideal.Operations
namespace PPTRank
open scoped BigOperators

/-- On the genuine weighted Koszul complex, multiplying any cocycle
by any element of the actual ideal of equations gives an actual boundary,
with a specific signed chain primitive. -/
theorem actual_weighted_koszul_equation_ideal_annihilates_homogeneous_cocycles
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (w : I→R) (c : Finset I→R) (closed : ∀ s,weightedKoszulDifferential w c s=0)
    (n : ℕ) (degree : ∀ s,s.card≠n→c s=0)
    (f : R) (hf : f∈Ideal.span (Set.range w)) :
    ∃ p : Finset I→R,(∀ s,s.card+1≠n→p s=0) ∧
      ∀ s,weightedKoszulDifferential w p s=f*c s := by
  classical
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  have H (i : I) (s : Finset I) :
      weightedKoszulDifferential w (cechIncidenceToggle i c) s=w i*c s := by
    have h := weighted_koszul_generator_is_null_homotopic i w c s
    have hz : cechIncidenceToggle i (weightedKoszulDifferential w c) s=0 := by
      unfold cechIncidenceToggle
      split_ifs <;> simp [closed]
    rwa [hz,add_zero] at h
  refine ⟨fun s => ∑ i,a i*cechIncidenceToggle i c s,?_,fun s => ?_⟩
  · intro s hs
    apply Finset.sum_eq_zero
    intro i _
    unfold cechIncidenceToggle
    by_cases hi : i∈s
    · rw [if_pos hi,mul_zero]
    · have h : (insert i s).card≠n := by rwa [Finset.card_insert_of_not_mem hi]
      rw [if_neg hi,degree _ h,mul_zero,mul_zero]
  · have hsum : weightedKoszulDifferential w (fun s => ∑ i,a i*cechIncidenceToggle i c s) s =
          ∑ i,a i*weightedKoszulDifferential w (cechIncidenceToggle i c) s := by
      unfold weightedKoszulDifferential
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    simp_rw [H,←mul_assoc,←Finset.sum_mul]
    exact congrArg (fun x : R => x*c s) ha


#print axioms actual_weighted_koszul_equation_ideal_annihilates_homogeneous_cocycles
end PPTRank
