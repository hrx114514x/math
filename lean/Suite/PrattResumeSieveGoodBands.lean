import Suite.PrattResumeAffineDiscriminant

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Literal affine sieve on good prime bands with the manuscript's actual
    integer discriminant. Finite CRT, prime exclusion, signed main term and
    cutoff-square endpoint are proved together. This leaves estimation
    of the displayed main term (not a local nondegeneracy assumption). -/
theorem pratt_actual_affine_good_bands (B : I→Finset ℕ) (K : I→ℕ) (Z R N q : ℕ)
    [NeZero R] (r : ZMod R) (a b : J → ℕ)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (ha : ∀ j,0<a j)
    (hGood : ∀ i p,p ∈ B i→ p.Prime ∧ p<q ∧ Fintype.card J≤p ∧
      (¬p∣R) ∧ ¬p∣prattAffineDiscriminant a b) :
    (∑ x ∈ Finset.range N,
       if ((q+x:ℕ):ZMod R)=r ∧ ∀ j,(a j*(q+x)+b j).Prime then (1:ℤ) else 0 : ℤ) ≤
      (∑ u : UpperSieveChoices B K, (upperSieveSign u:ℝ) *
        ((N:ℝ)*((Fintype.card J^(upperSieveDenominator u).primeFactors.card:ℕ):ℝ)/
          ((upperSieveDenominator u:ℝ)*(R:ℝ))))+(Z:ℝ)^2 := by
  classical
  have hP (i : I) (p : ℕ) (hp : p∈B i) := (hGood i p hp).1
  have hDF (u : UpperSieveChoices B K) (p : ℕ) (hp : p∈(upperSieveDenominator u).primeFactors) :
      ∃ i,p∈B i := by
    rw [show (upperSieveDenominator u).primeFactors=upperSieveUnion u from
      Nat.primeFactors_prod (upperSieveUnion_prime hP u)] at hp
    obtain ⟨i,_,hpi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i,((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1 hpi⟩
  refine pratt_actual_affine_sieve_interval B K Z R N q r a b hP hB hZ ?_ ?_ ?_ ?_ ?_
  · intro u
    unfold upperSieveDenominator
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    have hBi := ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1 hi
    have H := hGood i p hBi
    exact H.1.coprime_iff_not_dvd.mpr H.2.2.2.1
  · intro u p j
    obtain ⟨i,hi⟩ := hDF u p.val p.prop
    exact (prattAffineDiscriminant_good a b p.val (hGood i p.val hi).2.2.2.2).1 j
  · intro u p j k hjk
    obtain ⟨i,hi⟩ := hDF u p.val p.prop
    exact (prattAffineDiscriminant_good a b p.val (hGood i p.val hi).2.2.2.2).2 j k hjk
  · intro u p
    obtain ⟨i,hi⟩ := hDF u p.val p.prop
    exact (hGood i p.val hi).2.2.1
  · intro x _ i p hp j
    have HH := (hGood i p hp).2.1
    have H' := Nat.mul_le_mul_right (q+x) (ha j)
    simp only [one_mul] at H'
    omega

#print axioms pratt_actual_affine_good_bands
end
end Pratt
