import Suite.FranklSingleBox

namespace FranklSingleBox
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If all thresholds are at the top there is one profile; otherwise there
are exactly two (not just an upper bound independent of the input grid). -/
theorem one_query_profiles (X : Finset (I → ℕ)) (m e : I → ℕ)
    (hex : FranklThreshold.admissible m e)
    (hX : ∀ x, x ∈ X ↔ FranklThreshold.admissible m x) :
    (X.image (FranklThreshold.answers {e})).card =
      if e = m then 1 else 2 := by
  have hm : ∀ i, 1 ≤ m i := fun i => (hex i).1.trans (hex i).2
  let one : I → ℕ := fun _ => 1
  have hone : one ∈ X := (hX _).mpr (fun i => ⟨le_rfl,hm i⟩)
  have hO : FranklThreshold.answers {e} one = {e} := by
    have heone : one ≤ e := fun i => (hex i).1
    simp [FranklThreshold.answers,filter_singleton,heone]
  have hTop : m ∈ X := (hX _).mpr (fun i => ⟨hm i,le_rfl⟩)
  by_cases he : e = m
  · have hh : X.image (FranklThreshold.answers {e}) = {{e}} := by
      ext A
      constructor
      · intro hA
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
        have hxe : x ≤ e := fun i => he.symm ▸ ((hX x).mp hx i).2
        simp [FranklThreshold.answers,filter_singleton,hxe]
      · intro hA
        exact mem_image.mpr ⟨one,hone,hO.trans (mem_singleton.mp hA).symm⟩
    simp only [hh,if_pos he,card_singleton]
  · have hno : ¬ m ≤ e := fun h => he (le_antisymm (fun i => (hex i).2) h)
    have hM : FranklThreshold.answers {e} m = ∅ := by
      simp [FranklThreshold.answers,filter_singleton,hno]
    have hh : X.image (FranklThreshold.answers {e}) = {∅,{e}} := by
      ext A
      constructor
      · intro hA
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
        by_cases h : x ≤ e <;> simp [FranklThreshold.answers,filter_singleton,h]
      · intro hA
        simp only [mem_insert,mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact mem_image.mpr ⟨m,hTop,hM⟩
        · exact mem_image.mpr ⟨one,hone,hO⟩
    rw [hh,if_neg he]
    apply card_pair
    intro he'
    have hem : e ∈ (∅ : Finset (I → ℕ)) := he'.symm ▸ mem_singleton_self e
    exact not_mem_empty _ hem

theorem pass_proper_heads (m e : I → ℕ) (hex : FranklThreshold.admissible m e) (i : I) :
    pass ((univ.filter (fun j => e j < m j)).erase i) (fun j => (e j:ℝ)/(m j:ℝ)) =
      FranklThreshold.visibility m i e := by
  unfold pass FranklThreshold.visibility
  apply Finset.prod_subset
  · intro j hj
    exact mem_erase.mpr ⟨ne_of_mem_erase hj,mem_univ _⟩
  · intro j hj hsmall
    have h1 : ¬ e j < m j := by
      intro hh
      exact hsmall (mem_erase.mpr ⟨ne_of_mem_erase hj,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    have h2 : e j = m j := le_antisymm (hex j).2 (not_lt.mp h1)
    have hm : 0 < (m j:ℝ) := by
      exact_mod_cast (show 0 < m j from (hex j).1.trans (hex j).2)
    rw [h2,div_self hm.ne']

/-- The full harmonic theorem for one arbitrary principal-box query on an
arbitrary finite product of chains, with the original visibility expression
and exact profile cardinality, not a restricted dimension or bounded sample. -/
theorem single_query_harmonic (X : Finset (I → ℕ)) (m e : I → ℕ)
    (hex : FranklThreshold.admissible m e)
    (hX : ∀ x, x ∈ X ↔ FranklThreshold.admissible m x) :
    (∑ i ∈ univ.filter (fun j => e j < m j),
      Real.log (((e i:ℝ)+1)/(e i:ℝ))*FranklThreshold.visibility m i e) ≤
        Real.log ((X.image (FranklThreshold.answers {e})).card : ℝ) := by
  rw [one_query_profiles X m e hex hX]
  split_ifs with h
  · subst e
    simp
  · push_cast
    have hl := single_score_chain (univ.filter (fun j => e j < m j)) e m
      (fun i hi => ⟨(hex i).1,(mem_filter.mp hi).2⟩)
    simpa only [pass_proper_heads m e hex] using hl

end
end FranklSingleBox

#print axioms FranklSingleBox.one_query_profiles
#print axioms FranklSingleBox.single_query_harmonic
