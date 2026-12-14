import Suite.RankV10ProductCechSupportedMonomial
import Suite.RankV10ProjectiveCechLaurentRange
namespace PPTRank
open scoped BigOperators

abbrev ProjectiveProductLaurentCochain (I J R : Type*) [Zero R] :=
  Finset I→Finset J→(((I→ℤ)×(J→ℤ))→₀R)

noncomputable def productCechLaurentDifferential {I J R : Type*}
    [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : ProjectiveProductLaurentCochain I J R) (s : Finset I) (t : Finset J) :
    ((I→ℤ)×(J→ℤ))→₀R :=
  (∑ i∈s, (-1:R)^(cechPrecedingCount s i) • c (s.erase i) t) +
  (-1:R)^s.card • (∑ i∈t, (-1:R)^(cechPrecedingCount t i) • c s (t.erase i))

theorem productCechLaurentDifferential_apply {I J R : Type*}
    [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : ProjectiveProductLaurentCochain I J R) (s : Finset I) (t : Finset J)
    (a : (I→ℤ)×(J→ℤ)) :
    productCechLaurentDifferential c s t a=productCechDifferential (fun u v => c u v a) s t := by
  unfold productCechLaurentDifferential productCechDifferential cechIncidenceDifferential
  simp only [Finsupp.add_apply,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]

noncomputable def productCechLaurentActive {I J R : Type*}
    [Fintype I] [Fintype J] [CommRing R] (c : ProjectiveProductLaurentCochain I J R) :
    Finset ((I→ℤ)×(J→ℤ)) := by
  classical
  exact Finset.univ.biUnion (fun p : Finset I×Finset J => (c p.1 p.2).support)

theorem productCechLaurent_outside_active_zero {I J R : Type*}
    [Fintype I] [Fintype J] [CommRing R]
    (c : ProjectiveProductLaurentCochain I J R) (a : (I→ℤ)×(J→ℤ))
    (ha : a∉productCechLaurentActive c) (s : Finset I) (t : Finset J) : c s t a=0 := by
  classical
  by_contra h
  exact ha (Finset.mem_biUnion.mpr ⟨(s,t),Finset.mem_univ _,Finsupp.mem_support_iff.mpr h⟩)

/-- Coefficientwise product-grid primitive becomes a genuinely finite
Laurent cochain, preserving the twist and both chart-local supports. -/
theorem product_laurent_cech_subcomplex_acyclic_with_monomial_toggles
    {I J R : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J] [CommRing R]
    (q : ℕ) (c : ProjectiveProductLaurentCochain I J R)
    (support : ∀ s t a,¬productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
      (cechLaurentNegativeSupport a.2) s t→c s t a=0)
    (degree : ∀ s t,s.card+t.card≠q+2→c s t=0)
    (closed : ∀ s t,productCechLaurentDifferential c s t=0)
    (kill : ∀ a∈productCechLaurentActive c,
      ((cechLaurentNegativeSupport a.1).Nonempty ∧ ∃ k,k∉cechLaurentNegativeSupport a.1) ∨
      ((cechLaurentNegativeSupport a.2).Nonempty ∧ ∃ k,k∉cechLaurentNegativeSupport a.2)) :
    ∃ e : ProjectiveProductLaurentCochain I J R,
      (∀ s t a,¬productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
        (cechLaurentNegativeSupport a.2) s t→e s t a=0) ∧
      (∀ s t,s.card+t.card≠q+1→e s t=0) ∧
      (productCechLaurentActive e⊆productCechLaurentActive c) ∧
      ∀ s t,productCechLaurentDifferential e s t=c s t := by
  classical
  let E := productCechLaurentActive c
  have hP (a : (I→ℤ)×(J→ℤ)) (ha : a∈E) :=
    product_cech_monomial_supported_cycle_has_primitive
      (cechLaurentNegativeSupport a.1) (cechLaurentNegativeSupport a.2) q
      (fun s t => c s t a) (fun s t => support s t a)
      (fun s t h => by change c s t a=0; rw [degree s t h,Finsupp.zero_apply])
      (fun s t => by rw [←productCechLaurentDifferential_apply c s t a,closed s t,Finsupp.zero_apply])
      (kill a ha)
  let p (a : (I→ℤ)×(J→ℤ)) (s : Finset I) (t : Finset J) : R :=
    if ha : a∈E then Classical.choose (hP a ha) s t else 0
  let e (s : Finset I) (t : Finset J) : ((I→ℤ)×(J→ℤ))→₀R :=
    Finsupp.onFinset E (fun a => p a s t) (by
      intro a h
      by_contra ha
      exact h (dif_neg ha))
  have eIn (a : (I→ℤ)×(J→ℤ)) (ha : a∈E) (s : Finset I) (t : Finset J) :
      e s t a=Classical.choose (hP a ha) s t :=
    Finsupp.onFinset_apply.trans (dif_pos ha)
  have eOut (a : (I→ℤ)×(J→ℤ)) (ha : a∉E) (s : Finset I) (t : Finset J) :
      e s t a=0 := Finsupp.onFinset_apply.trans (dif_neg ha)
  refine ⟨e,?_,?_,?_,?_⟩
  · intro s t a hs
    by_cases ha : a∈E
    · exact (eIn a ha s t).trans ((Classical.choose_spec (hP a ha)).1 s t hs)
    · exact eOut a ha s t
  · intro s t hs
    ext a
    by_cases ha : a∈E
    · exact (eIn a ha s t).trans ((Classical.choose_spec (hP a ha)).2.1 s t hs)
    · exact eOut a ha s t
  · intro a ha
    by_contra hn
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ha
    exact Finsupp.mem_support_iff.mp hp (eOut a hn p.1 p.2)
  · intro s t
    ext a
    rw [productCechLaurentDifferential_apply]
    by_cases ha : a∈E
    · simp_rw [eIn a ha]
      exact (Classical.choose_spec (hP a ha)).2.2 s t
    · rw [productCechLaurent_outside_active_zero c a ha s t]
      simp [productCechDifferential,cechIncidenceDifferential,eOut a ha]

#print axioms product_laurent_cech_subcomplex_acyclic_with_monomial_toggles
end PPTRank
