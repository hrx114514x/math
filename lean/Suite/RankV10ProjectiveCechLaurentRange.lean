import Suite.RankV10ActualCechLaurentCochains
import Suite.RankV10CechLaurentMonomialDegreeModel
namespace PPTRank
open scoped BigOperators

/-- Exponent vectors with degree strictly between -number of
coordinates and zero have genuine, nonempty, proper negative support. -/
theorem projective_laurent_negative_twist_has_nonempty_proper_support
    {I : Type*} [Fintype I] (a : I→ℤ) (t : ℤ) (hA : ∑ i,a i=t)
    (tLow : -(Fintype.card I : ℤ)<t) (tHigh : t<0) :
    (cechLaurentNegativeSupport a).Nonempty ∧
      ∃ i,i∉cechLaurentNegativeSupport a := by
  classical
  have N (i : I) : i∈cechLaurentNegativeSupport a ↔ a i<0 := by
    simp [cechLaurentNegativeSupport]
  constructor
  · by_contra hn
    have h : ∀ i,0≤a i := fun i => le_of_not_gt (fun H => hn ⟨i,(N i).mpr H⟩)
    have H0 := projective_laurent_monomial_extreme_support_degree a t hA (Or.inl h)
    omega
  · by_contra hn
    have h : ∀ i,a i<0 := fun i => (N i).mp (Classical.byContradiction fun u => hn ⟨i,u⟩)
    have H0 := projective_laurent_monomial_extreme_support_degree a t hA (Or.inr h)
    omega

/-- Actual finite Laurent Čech cochains: every positive cocycle of a
negative twist strictly larger than minus the number of coordinates is
a boundary, with unchanged allowed local Laurent supports. -/
theorem actual_projective_laurent_cech_negative_band_positive_vanishes
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (t : ℤ) (tLow : -(Fintype.card I : ℤ)<t) (tHigh : t<0)
    (q : ℕ) (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠q+2→c s=0)
    (monomialDegree : ∀ a∈cechLaurentActive c,∑ i,a i=t)
    (closed : ∀ s,cechLaurentDifferential c s=0) :
    ∃ e : ProjectiveLaurentCochain I R,
      (∀ s a,¬cechLaurentNegativeSupport a⊆s→e s a=0) ∧
      (∀ s,s.card≠q+1→e s=0) ∧ (cechLaurentActive e⊆cechLaurentActive c) ∧
      ∀ s,cechLaurentDifferential e s=c s := by
  exact actual_laurent_cech_positive_acyclic_of_proper_monomial_support q c support degree closed
    (fun a ha => (projective_laurent_negative_twist_has_nonempty_proper_support a t (monomialDegree a ha) tLow tHigh).2)

/-- The same strict negative band has zero degree-zero cohomology;
this is the remaining row in the double Čech vanishing range. -/
theorem actual_projective_laurent_cech_negative_band_zero_vanishes
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (t : ℤ) (tLow : -(Fintype.card I : ℤ)<t) (tHigh : t<0)
    (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠1→c s=0)
    (monomialDegree : ∀ a∈cechLaurentActive c,∑ i,a i=t)
    (closed : ∀ s,cechLaurentDifferential c s=0) : c=0 := by
  classical
  ext s a
  by_cases ha : a∈cechLaurentActive c
  · obtain ⟨hNonempty,k,hk⟩ :=
      projective_laurent_negative_twist_has_nonempty_proper_support a t (monomialDegree a ha) tLow tHigh
    have H := projective_cech_nonempty_proper_negative_support_zero_cycle_eq_zero
      _ hNonempty k hk (fun s => c s a) (fun s h => support s a h)
      (fun s h => by change c s a=0; rw [degree s h,Finsupp.zero_apply])
      (fun s => by rw [←cechLaurentDifferential_apply c s a,closed s,Finsupp.zero_apply])
    exact congrFun H s
  · exact cechLaurent_outside_active_eq_zero c a ha s

#print axioms projective_laurent_negative_twist_has_nonempty_proper_support
#print axioms actual_projective_laurent_cech_negative_band_positive_vanishes
#print axioms actual_projective_laurent_cech_negative_band_zero_vanishes
end PPTRank
