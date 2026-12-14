import Suite.RankV10CechLaurentToggleSign
namespace PPTRank
open scoped BigOperators

/-- The degree-q summand has ordinary-coordinate cochains only on
subsets with q+1 elements. A toggled primitive of a degree-(q+1)
cochain is genuinely degree q. -/
theorem cech_toggle_lowers_actual_cardinality_degree
    {I R : Type*} [LinearOrder I] [CommRing R]
    (k : I) (c : Finset I→R) (q : ℕ)
    (supp : ∀ s,s.card≠q+2→c s=0) :
    ∀ s,s.card≠q+1→cechIncidenceToggle k c s=0 := by
  intro s hs
  unfold cechIncidenceToggle
  split_ifs with h
  · rfl
  · have hn : (insert k s).card≠q+2 := by
      rw [Finset.card_insert_of_not_mem h]
      omega
    rw [supp _ hn,mul_zero]

/-- A Laurent monomial with a proper negative support gives no positive
projective Čech cohomology. Produces an actual signed primitive which
retains both support and the exact homogeneous cochain degree. -/
theorem projective_cech_proper_negative_support_positive_cycle_has_primitive
    {I R : Type*} [LinearOrder I] [CommRing R]
    (N : Finset I) (k : I) (hk : k∉N) (q : ℕ) (c : Finset I→R)
    (supp : ∀ s,¬N⊆s→c s=0)
    (deg : ∀ s,s.card≠q+2→c s=0)
    (closed : ∀ s,cechIncidenceDifferential c s=0) :
    ∃ e : Finset I→R, (∀ s,¬N⊆s→e s=0) ∧
      (∀ s,s.card≠q+1→e s=0) ∧ ∀ s,cechIncidenceDifferential e s=c s := by
  refine ⟨cechIncidenceToggle k c,cech_toggle_preserves_laurent_support N k hk c supp,
    cech_toggle_lowers_actual_cardinality_degree k c q deg,?_⟩
  intro s
  have H := cech_incidence_toggle_is_contracting_homotopy k c s
  have h'' : cechIncidenceToggle k (cechIncidenceDifferential c) s=0 := by
    unfold cechIncidenceToggle
    split_ifs <;> simp [closed]
  rwa [h'',add_zero] at H

/-- For nonempty proper negative support, degree zero is also acyclic
for the nonaugmented projective complex. The augmented primitive would
lie on the empty subset, which cannot support such a monomial. -/
theorem projective_cech_nonempty_proper_negative_support_zero_cycle_eq_zero
    {I R : Type*} [LinearOrder I] [CommRing R]
    (N : Finset I) (hN : N.Nonempty) (k : I) (hk : k∉N) (c : Finset I→R)
    (supp : ∀ s,¬N⊆s→c s=0)
    (deg : ∀ s,s.card≠1→c s=0)
    (closed : ∀ s,cechIncidenceDifferential c s=0) :
    c=0 := by
  have hprimSupp := cech_toggle_preserves_laurent_support N k hk c supp
  have hToggle : cechIncidenceToggle k c=0 := by
    ext s
    by_cases hs : s=∅
    · subst s
      exact hprimSupp _ (by simpa using hN.ne_empty)
    · unfold cechIncidenceToggle
      split_ifs with h
      · rfl
      · have hp : 0<s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        have hn : (insert k s).card≠1 := by
          rw [Finset.card_insert_of_not_mem h]
          omega
        rw [deg _ hn,mul_zero]
        rfl
  ext s
  have H := cech_incidence_toggle_is_contracting_homotopy k c s
  rw [hToggle] at H
  have h'' : cechIncidenceToggle k (cechIncidenceDifferential c) s=0 := by
    unfold cechIncidenceToggle
    split_ifs <;> simp [closed]
  rw [h'',add_zero] at H
  exact H.symm.trans (by simp [cechIncidenceDifferential])

/-- With empty negative support the nonaugmented degree-zero Čech
kernel consists exactly of the constant data on singleton charts. -/
theorem projective_cech_zero_cycle_constant_on_coordinate_charts
    {I R : Type*} [LinearOrder I] [CommRing R]
    (i k : I) (c : Finset I→R)
    (closed : ∀ s,cechIncidenceDifferential c s=0) :
    c {i}=c {k} := by
  have H := cech_incidence_toggle_is_contracting_homotopy k c ({i}:Finset I)
  have Z : cechIncidenceToggle k (cechIncidenceDifferential c) {i}=0 := by
    unfold cechIncidenceToggle
    split_ifs <;> simp [closed]
  rw [Z,add_zero] at H
  have hCount : cechPrecedingCount ({i}:Finset I) i=0 := by simp [cechPrecedingCount,Finset.filter_singleton]
  simpa [cechIncidenceDifferential,cechIncidenceToggle,cechPrecedingCount,Finset.filter_singleton] using H.symm

/-- A monomial with full negative support occurs only on the terminal
coordinate intersection, hence just in the top Čech degree. -/
theorem projective_cech_full_support_cochain_degree
    {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    (q : ℕ) (c : Finset I→R)
    (supp : ∀ s,¬Finset.univ⊆s→c s=0)
    (deg : ∀ s,s.card≠q+1→c s=0)
    (nonzero : ∃ s,c s≠0) : q+1=Fintype.card I := by
  obtain ⟨s,hs⟩ := nonzero
  have hfull : Finset.univ⊆s := by
    by_contra h
    exact hs (supp s h)
  have hs' : s=Finset.univ := Finset.univ_subset_iff.mp hfull
  have hdeg : s.card=q+1 := not_ne_iff.mp (fun h => hs (deg s h))
  rw [hs',Finset.card_univ] at hdeg
  exact hdeg.symm

#print axioms projective_cech_zero_cycle_constant_on_coordinate_charts
#print axioms projective_cech_full_support_cochain_degree
#print axioms projective_cech_proper_negative_support_positive_cycle_has_primitive
#print axioms projective_cech_nonempty_proper_negative_support_zero_cycle_eq_zero
end PPTRank
