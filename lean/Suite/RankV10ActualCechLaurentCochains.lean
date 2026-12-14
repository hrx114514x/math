import Suite.RankV10CechProjectiveMonomialAcyclic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Powerset

namespace PPTRank
open scoped BigOperators

/-- Finite Laurent-polynomial coefficients on every coordinate
intersection, indexed by the signed exponent vectors. -/
abbrev ProjectiveLaurentCochain (I R : Type*) [Zero R] :=
  Finset I → ((I→ℤ)→₀ R)

noncomputable def cechLaurentDifferential {I R : Type*} [LinearOrder I] [CommRing R]
    (c : ProjectiveLaurentCochain I R) (s : Finset I) : (I→ℤ)→₀R :=
  ∑ i∈s, ((-1:R)^(cechPrecedingCount s i)) • c (s.erase i)

theorem cechLaurentDifferential_apply {I R : Type*} [LinearOrder I] [CommRing R]
    (c : ProjectiveLaurentCochain I R) (s : Finset I) (a : I→ℤ) :
    cechLaurentDifferential c s a=cechIncidenceDifferential (fun u => c u a) s := by
  unfold cechLaurentDifferential cechIncidenceDifferential
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.smul_apply,smul_eq_mul]

noncomputable def cechLaurentNegativeSupport {I : Type*} [Fintype I] (a : I→ℤ) : Finset I :=
  Finset.univ.filter (fun i => a i<0)

noncomputable def cechLaurentActive {I R : Type*} [Fintype I] [CommRing R]
    (c : ProjectiveLaurentCochain I R) : Finset (I→ℤ) := by
  classical
  exact Finset.univ.biUnion (fun s : Finset I => (c s).support)

theorem cechLaurent_outside_active_eq_zero
    {I R : Type*} [Fintype I] [CommRing R]
    (c : ProjectiveLaurentCochain I R) (a : I→ℤ)
    (h : a∉cechLaurentActive c) (s : Finset I) : c s a=0 := by
  classical
  by_contra h'
  exact h (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finsupp.mem_support_iff.mpr h'⟩)

/-- Actual Laurent-polynomial primitive at positive Čech degree,
when every active exponent can toggle a coordinate outside its negative
support. The primitive is finite and retains that precise support. -/
theorem actual_laurent_cech_positive_acyclic_of_proper_monomial_support
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (q : ℕ) (c : ProjectiveLaurentCochain I R)
    (support : ∀ s a,¬cechLaurentNegativeSupport a⊆s→c s a=0)
    (degree : ∀ s,s.card≠q+2→c s=0)
    (closed : ∀ s,cechLaurentDifferential c s=0)
    (proper : ∀ a∈cechLaurentActive c,∃ i,i∉cechLaurentNegativeSupport a) :
    ∃ e : ProjectiveLaurentCochain I R,
      (∀ s a,¬cechLaurentNegativeSupport a⊆s→e s a=0) ∧
      (∀ s,s.card≠q+1→e s=0) ∧ (cechLaurentActive e⊆cechLaurentActive c) ∧
      ∀ s,cechLaurentDifferential e s=c s := by
  classical
  let E := cechLaurentActive c
  have p (a : I→ℤ) (ha : a∈E) := proper a ha
  have closedA (a : I→ℤ) (s : Finset I) : cechIncidenceDifferential (fun t => c t a) s=0 := by
    rw [←cechLaurentDifferential_apply c s a,closed s,Finsupp.zero_apply]
  let h (a : I→ℤ) (s : Finset I) : R :=
    if ha : a∈E then cechIncidenceToggle (Classical.choose (p a ha)) (fun t => c t a) s else 0
  let e (s : Finset I) : (I→ℤ)→₀R :=
    Finsupp.onFinset E (fun a => h a s) (by
      intro a ha
      by_contra hn
      exact ha (dif_neg hn))
  have he (s : Finset I) (a : I→ℤ) : e s a=h a s := Finsupp.onFinset_apply
  have hzero (a : I→ℤ) (ha : a∉E) (s : Finset I) : e s a=0 :=
    (he s a).trans (dif_neg ha)
  refine ⟨e,?_,?_,?_,?_⟩
  · intro s a hs
    by_cases ha : a∈E
    · rw [he,show h a s=_ from dif_pos ha]
      exact cech_toggle_preserves_laurent_support _ _ (Classical.choose_spec (p a ha)) _ (fun t => support t a) _ hs
    · exact hzero a ha s
  · intro s hs
    ext a
    by_cases ha : a∈E
    · rw [he,show h a s=_ from dif_pos ha,Finsupp.zero_apply]
      exact cech_toggle_lowers_actual_cardinality_degree _ _ q (fun t ht => by rw [degree t ht,Finsupp.zero_apply]) _ hs
    · exact hzero a ha s
  · intro a ha
    by_contra hn
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
    exact Finsupp.mem_support_iff.mp hs (hzero a hn s)
  · intro s
    ext a
    rw [cechLaurentDifferential_apply]
    by_cases ha : a∈E
    · let k := Classical.choose (p a ha)
      have H (t : Finset I) : e t a=cechIncidenceToggle k (fun w => c w a) t :=
        (he t a).trans (dif_pos ha)
      simp_rw [H]
      have K := cech_incidence_toggle_is_contracting_homotopy k (fun w => c w a) s
      have hz : cechIncidenceToggle k (cechIncidenceDifferential (fun w => c w a)) s=0 := by
        unfold cechIncidenceToggle
        split_ifs <;> simp [closedA]
      rwa [hz,add_zero] at K
    · rw [cechLaurent_outside_active_eq_zero c a ha s]
      simp [cechIncidenceDifferential,hzero a ha]

#print axioms actual_laurent_cech_positive_acyclic_of_proper_monomial_support
end PPTRank
