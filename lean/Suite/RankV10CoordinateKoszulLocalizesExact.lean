import Suite.RankV10CoordinateKoszulPolynomialExact
import Mathlib.RingTheory.Localization.Integer
namespace PPTRank
open scoped BigOperators

theorem weighted_koszul_differential_ring_map
    {I R S : Type*} [LinearOrder I] [CommRing R] [CommRing S]
    (f : R→+*S) (w : I→R) (c : Finset I→R) (s : Finset I) :
    f (weightedKoszulDifferential w c s)=
      weightedKoszulDifferential (f∘w) (f∘c) s := by
  unfold weightedKoszulDifferential
  simp only [map_sum,map_mul,map_pow,map_neg,map_one,Function.comp_apply]

theorem weighted_koszul_differential_globally_scales
    {I R : Type*} [LinearOrder I] [CommRing R]
    (w : I→R) (c : Finset I→R) (r : R) (s : Finset I) :
    weightedKoszulDifferential w (fun u => r*c u) s=r*weightedKoszulDifferential w c s := by
  unfold weightedKoszulDifferential
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The verified coordinate Koszul exactness persists in arbitrary
injective localization of the polynomial coefficient ring. -/
theorem coordinate_koszul_localization_cycle_below_normal_rank_is_boundary
    {I R S : Type*} [Fintype I] [LinearOrder I] [CommRing R] [CommRing S]
    (L : Submonoid (MvPolynomial I R)) [Algebra (MvPolynomial I R) S] [IsLocalization L S]
    (inj : Function.Injective (algebraMap (MvPolynomial I R) S))
    (A : Finset I) (p : ℕ) (hp : p < A.card)
    (c : Finset I→S)
    (degree : ∀ s,s.card≠p→c s=0)
    (closed : ∀ s,weightedKoszulDifferential
      (fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0) c s=0) :
    ∃ e : Finset I→S,
      (∀ s,s.card+1≠p→e s=0) ∧
      ∀ s,weightedKoszulDifferential
        (fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0) e s=c s := by
  classical
  let f := algebraMap (MvPolynomial I R) S
  let w (i : I) : MvPolynomial I R := if i∈A then MvPolynomial.X i else 0
  have hw : (fun i => if i∈A then f (MvPolynomial.X i) else 0)=f∘w := by
    funext i
    by_cases H : i∈A <;> simp [w,H]
  change ∀ s,weightedKoszulDifferential (fun i => if i∈A then f (MvPolynomial.X i) else 0) c s=0 at closed
  rw [hw] at closed
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite L c
  choose a hA using hd
  have hA' (s : Finset I) : f (a s)=f (d:MvPolynomial I R)*c s := by
    simpa [f,Algebra.smul_def] using hA s
  have hD (s : Finset I) (hs : s.card≠p) : a s=0 := by
    apply inj
    change f (a s)=f 0
    rw [hA',degree s hs,mul_zero,map_zero]
  have hC (s : Finset I) : weightedKoszulDifferential w a s=0 := by
    apply inj
    change f (weightedKoszulDifferential w a s)=f 0
    rw [weighted_koszul_differential_ring_map,map_zero]
    change weightedKoszulDifferential (f∘w) (fun s => f (a s)) s=0
    simp_rw [hA',weighted_koszul_differential_globally_scales,closed,mul_zero]
  obtain ⟨b,hB,hEq⟩ := coordinate_koszul_polynomial_cycle_below_normal_rank_is_boundary A p hp a hD hC
  have hUnit : IsUnit (f (d:MvPolynomial I R)) := IsLocalization.map_units S d
  let u := hUnit.unit
  have hu : (u:S)=f (d:MvPolynomial I R) := hUnit.unit_spec
  let e (s : Finset I) : S := (↑u⁻¹:S)*f (b s)
  refine ⟨e,?_,?_⟩
  · intro s hs
    simp [e,hB s hs]
  · change ∀ s,weightedKoszulDifferential (fun i => if i∈A then f (MvPolynomial.X i) else 0) e s=c s
    rw [hw]
    intro s
    change weightedKoszulDifferential (f∘w) (fun s => (↑u⁻¹:S)*f (b s)) s=c s
    rw [weighted_koszul_differential_globally_scales]
    change (↑u⁻¹:S)*weightedKoszulDifferential (f∘w) (f∘b) s=c s
    rw [←weighted_koszul_differential_ring_map,hEq s,hA',←hu,←mul_assoc]
    simp

#print axioms coordinate_koszul_localization_cycle_below_normal_rank_is_boundary
end PPTRank
