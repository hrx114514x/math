import Suite.RankV10ProjectiveCechLaurentRange
namespace PPTRank
open scoped BigOperators

/-- Below the top Čech degree, an active coefficient cannot have full
negative support: its allowed coordinate intersection is too small. -/
theorem actual_laurent_cech_active_exponents_proper_below_top
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (n : ℕ) (hn : n<Fintype.card I) (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠n→c s=0) :
    ∀ a∈cechLaurentActive c,∃ i,i∉cechLaurentNegativeSupport a := by
  classical
  intro a ha
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
  have hz := Finsupp.mem_support_iff.mp hs
  have hs' : s.card=n := by
    by_contra h
    exact hz (by rw [degree s h,Finsupp.zero_apply])
  have hN : cechLaurentNegativeSupport a⊆s := by
    by_contra H
    exact hz (support s a H)
  have hne : s≠Finset.univ := by
    intro H
    rw [H,Finset.card_univ] at hs'
    omega
  obtain ⟨i,hi⟩ : ∃ i,i∉s := by
    by_contra h
    apply hne
    apply Finset.eq_univ_of_forall
    intro i
    by_contra h'
    exact h ⟨i,h'⟩
  exact ⟨i,fun H => hi (hN H)⟩

/-- Ordinary positive Čech degrees below top are acyclic for every
twist represented by actual finite Laurent coefficients. -/
theorem actual_projective_laurent_cech_positive_below_top_vanishes
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (q : ℕ) (hq : q+2<Fintype.card I) (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠q+2→c s=0)
    (closed : ∀ s,cechLaurentDifferential c s=0) :
    ∃ e : ProjectiveLaurentCochain I R,
      (∀ s a,¬cechLaurentNegativeSupport a⊆s→e s a=0) ∧
      (∀ s,s.card≠q+1→e s=0) ∧ (cechLaurentActive e⊆cechLaurentActive c) ∧
      ∀ s,cechLaurentDifferential e s=c s := by
  exact actual_laurent_cech_positive_acyclic_of_proper_monomial_support q c support degree closed
    (actual_laurent_cech_active_exponents_proper_below_top (q+2) hq c support degree)

/-- For a truly positive-size projective space, degree-zero ordinary
Čech cohomology vanishes for every negative twist (including twists at
which top cohomology need not vanish). -/
theorem actual_projective_laurent_cech_negative_twist_zero_vanishes
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (hI : 1<Fintype.card I) (t : ℤ) (ht : t<0)
    (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠1→c s=0)
    (monomialDegree : ∀ a∈cechLaurentActive c,∑ i,a i=t)
    (closed : ∀ s,cechLaurentDifferential c s=0) : c=0 := by
  classical
  ext s a
  by_cases ha : a∈cechLaurentActive c
  · have hNonempty : (cechLaurentNegativeSupport a).Nonempty := by
      by_contra hn
      have h : ∀ i,0≤a i := fun i => le_of_not_gt (fun H => hn ⟨i,by simp [cechLaurentNegativeSupport,H]⟩)
      have sumNonneg : 0≤∑ i,a i := Finset.sum_nonneg (fun i _ => h i)
      rw [monomialDegree a ha] at sumNonneg
      omega
    obtain ⟨k,hk⟩ := actual_laurent_cech_active_exponents_proper_below_top 1 hI c support degree a ha
    have H := projective_cech_nonempty_proper_negative_support_zero_cycle_eq_zero
      _ hNonempty k hk (fun s => c s a) (fun s h => support s a h)
      (fun s h => by change c s a=0; rw [degree s h,Finsupp.zero_apply])
      (fun s => by rw [←cechLaurentDifferential_apply c s a,closed s,Finsupp.zero_apply])
    exact congrFun H s
  · exact cechLaurent_outside_active_eq_zero c a ha s

#print axioms actual_laurent_cech_active_exponents_proper_below_top
#print axioms actual_projective_laurent_cech_positive_below_top_vanishes
#print axioms actual_projective_laurent_cech_negative_twist_zero_vanishes
end PPTRank
