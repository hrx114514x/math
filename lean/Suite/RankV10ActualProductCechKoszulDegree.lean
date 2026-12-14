import Suite.RankV10ActualProductLaurentCech
namespace PPTRank
open scoped BigOperators

private theorem nonempty_negative_of_negative_degree {I : Type*} [Fintype I]
    (a : I→ℤ) (h : (∑ i,a i)<0) : (cechLaurentNegativeSupport a).Nonempty := by
  classical
  by_contra hN
  have h' : 0≤∑ i,a i := Finset.sum_nonneg (fun i _ => le_of_not_gt fun hi => hN ⟨i,by simp [cechLaurentNegativeSupport,hi]⟩)
  omega

/-- At the actual Segre-Koszul twist O(t-j,-j), a column has no
potential incoming class of total degree -1. This is an actual
Laurent cochain primitive, not just index arithmetic. -/
theorem actual_segre_koszul_laurent_column_no_incoming_cohomology
    {I J R : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J] [CommRing R]
    (t j : ℕ) (hj : 0<j) (hD : j≤Fintype.card I+Fintype.card J-2)
    (ht : t<Fintype.card J)
    (c : ProjectiveProductLaurentCochain I J R)
    (support : ∀ s u a,¬productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
      (cechLaurentNegativeSupport a.2) s u→c s u a=0)
    (degree : ∀ s u,s.card+u.card≠(j-1)+2→c s u=0)
    (twists : ∀ a∈productCechLaurentActive c,
      (∑ i,a.1 i)=(t:ℤ)-j ∧ (∑ i,a.2 i)=-(j:ℤ))
    (closed : ∀ s u,productCechLaurentDifferential c s u=0) :
    ∃ e : ProjectiveProductLaurentCochain I J R,
      (∀ s u a,¬productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
        (cechLaurentNegativeSupport a.2) s u→e s u a=0) ∧
      (∀ s u,s.card+u.card≠(j-1)+1→e s u=0) ∧
      (productCechLaurentActive e⊆productCechLaurentActive c) ∧
      ∀ s u,productCechLaurentDifferential e s u=c s u := by
  classical
  apply product_laurent_cech_subcomplex_acyclic_with_monomial_toggles _ c support degree closed
  intro a ha
  obtain ⟨hA,hB⟩ := twists a ha
  by_cases hb : j<Fintype.card J
  · exact Or.inr (projective_laurent_negative_twist_has_nonempty_proper_support a.2 (-(j:ℤ)) hB (by omega) (by omega))
  · have hN : (cechLaurentNegativeSupport a.1).Nonempty := nonempty_negative_of_negative_degree _ (by rw [hA]; omega)
    have hM : (cechLaurentNegativeSupport a.2).Nonempty := nonempty_negative_of_negative_degree _ (by rw [hB]; omega)
    by_cases hLeft : ∃ k,k∉cechLaurentNegativeSupport a.1
    · exact Or.inl ⟨hN,hLeft⟩
    by_cases hRight : ∃ k,k∉cechLaurentNegativeSupport a.2
    · exact Or.inr ⟨hM,hRight⟩
    exfalso
    have hAllA : (Finset.univ : Finset I)⊆cechLaurentNegativeSupport a.1 := by
      intro k _
      by_contra hn
      exact hLeft ⟨k,hn⟩
    have hAllB : (Finset.univ : Finset J)⊆cechLaurentNegativeSupport a.2 := by
      intro k _
      by_contra hn
      exact hRight ⟨k,hn⟩
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ha
    have hval := Finsupp.mem_support_iff.mp hp
    have hAllowed : productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
        (cechLaurentNegativeSupport a.2) p.1 p.2 := by
      by_contra hn
      exact hval (support p.1 p.2 a hn)
    have hs : p.1=Finset.univ := Finset.univ_subset_iff.mp (hAllA.trans hAllowed.1)
    have hu : p.2=Finset.univ := Finset.univ_subset_iff.mp (hAllB.trans hAllowed.2.1)
    have hValDeg : p.1.card+p.2.card=(j-1)+2 := by
      by_contra hn
      exact hval (by rw [degree p.1 p.2 hn,Finsupp.zero_apply])
    rw [hs,hu,Finset.card_univ,Finset.card_univ] at hValDeg
    omega

#print axioms actual_segre_koszul_laurent_column_no_incoming_cohomology
end PPTRank
