import Suite.FranklV10ShiftMarkers
import Suite.FranklV10MaskedObserveInjective
import Suite.FranklV10MaskedCoarsenTower

namespace FranklV10ShiftMarkerEntropy
open Set Finset Function Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCoarsen
open FranklV10MaskedCoarsenTower FranklV10MaskedJointChain FranklV10MaskedObserveInjective
noncomputable section
variable {U M A : Type*} [Fintype A] [DecidableEq A]

theorem entropyTerm_unit_concave : ConcaveOn ℝ (Icc 0 1) entropyTerm := by
  let d := fun x : ℝ => -log x-1
  let c := fun x : ℝ => -(1/x)
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := d) (f'' := c) (convex_Icc (0:ℝ) 1)
    entropyTerm_continuous.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (entropyTerm_deriv hx.1.ne').hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    simpa only [d,c,one_div] using (((hasDerivAt_log hx.1.ne').neg).sub_const 1).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => neg_nonpos.mpr (div_nonneg zero_le_one hx.1.le)

theorem observed_cell_unit (S : Finset U) (p : U→ℝ) (f : U→A) (a : A)
    (hp : ∀ u∈S,0≤p u) (hP : ∑ u∈S,p u=1) : fiberMass S p f a∈Icc (0:ℝ) 1 := by
  refine ⟨mass_nonneg _ _ _ _ hp,?_⟩
  unfold fiberMass
  rw [← hP]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ => hp u hu)

theorem observed_entropy_nonnegative (S : Finset U) (p : U→ℝ) (f : U→A)
    (hp : ∀ u∈S,0≤p u) (hP : ∑ u∈S,p u=1) : 0≤obsEntropy S p f := by
  unfold obsEntropy
  apply sum_nonneg
  intro a _
  obtain ⟨h₀,h₁⟩ := observed_cell_unit S p f a hp hP
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h₀ (log_nonpos h₀ h₁))

theorem independent_marker_entropy (S : Finset U) (L : Finset M) (p : U→ℝ) (q : M→ℝ)
    (f : M→U→A) (hp : ∀ u∈S,0≤p u) (hP : ∑ u∈S,p u=1)
    (hq : ∀ m∈L,0≤q m) (hQ : ∑ m∈L,q m=1) :
    (∑ m∈L,q m*obsEntropy S p (f m))≤
      obsEntropy (L×ˢS) (fun w => q w.1*p w.2) (fun w => f w.1 w.2) := by
  unfold obsEntropy
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have hmass : fiberMass (L×ˢS) (fun w => q w.1*p w.2) (fun w => f w.1 w.2) a =
      ∑ m∈L,q m*fiberMass S p (f m) a := by
    unfold fiberMass
    rw [sum_filter,Finset.sum_product]
    apply sum_congr rfl
    intro m _
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro u _
    by_cases h : f m u=a <;> simp [h]
  rw [hmass]
  have hh := entropyTerm_unit_concave.le_map_sum hq hQ
    (fun m hm => observed_cell_unit S p (f m) a hp hP)
  simpa only [smul_eq_mul] using hh

/-- Entropy retained by randomized marker regularization: every good
marker preserves the entire input entropy by deterministic decoding. -/
theorem marker_recovery_entropy {S : Finset U} {L : Finset M} {p : U→ℝ} {q : M→ℝ}
    {f : M→U→A} {g : U→A} (hg : Injective g) (Good : Finset M) (hGood : Good⊆L)
    (hi : ∀ m∈Good,Injective (f m))
    (hp : ∀ u∈S,0≤p u) (hP : ∑ u∈S,p u=1) (hq : ∀ m∈L,0≤q m)
    (hQ : ∑ m∈L,q m=1) :
    (∑ m∈Good,q m)*obsEntropy S p g≤
      obsEntropy (L×ˢS) (fun w => q w.1*p w.2) (fun w => f w.1 w.2) := by
  calc
    _ = ∑ m∈Good,q m*obsEntropy S p (f m) := by
      rw [sum_mul]
      -- Recode both observations into the same product alphabet.
      have hs (m : M) (hm : m∈Good) : obsEntropy S p g=obsEntropy S p (f m) := by
        -- Direct correspondence on the finite support, including zero atoms.
        unfold obsEntropy
        have hpull (h : U→A) (hh : Injective h) :
            (∑ a : A,entropyTerm (fiberMass S p h a))=∑ u∈S,entropyTerm (p u) := by
          rw [← sum_subset (subset_univ (S.image h))]
          · rw [sum_image (fun _ _ _ _ h_eq => hh h_eq)]
            apply sum_congr rfl
            intro u hu
            have hF : S.filter (fun w => h w=h u)={u} := by
              ext w
              simp only [Finset.mem_filter,Finset.mem_singleton,hh.eq_iff]
              exact ⟨And.right,fun h => ⟨h.symm ▸ hu,h⟩⟩
            simp only [fiberMass,hF,sum_singleton]
          · intro a _ ha
            have hz : fiberMass S p h a=0 := by
              unfold fiberMass
              apply sum_eq_zero
              intro u hu
              exact (ha (mem_image.mpr ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)).elim
            simp [hz,entropyTerm]
        rw [hpull g hg,hpull (f m) (hi m hm)]
      exact sum_congr rfl (fun m hm => congrArg (q m * ·) (hs m hm))
    _ ≤ ∑ m∈L,q m*obsEntropy S p (f m) :=
      sum_le_sum_of_subset_of_nonneg hGood (fun m hm _ =>
        mul_nonneg (hq m hm) (observed_entropy_nonnegative S p (f m) hp hP))
    _ ≤ _ := independent_marker_entropy S L p q f hp hP hq hQ

end
end FranklV10ShiftMarkerEntropy
#print axioms FranklV10ShiftMarkerEntropy.marker_recovery_entropy
