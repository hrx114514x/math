import Suite.FKSSamplingListLawBridge

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual sparse support, obtained by scanning the current list,
rather than the mathematical (exponential) universe of matchings. -/
def samplingSparseSupport (L : List (SamplingAtom E)) : Finset (Finset E) :=
  (L.filter (fun p=>0<p.1)).toFinset.image Prod.snd

theorem sampling_sparse_support_card (L : List (SamplingAtom E)) :
    (samplingSparseSupport L).card≤L.length := by
  unfold samplingSparseSupport
  exact Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans (List.length_filter_le _ _))

theorem sampling_positive_list_weight_iff (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) (m : Finset E) :
    0<finiteSamplingListWeight m L ↔ ∃ p∈L,0<p.1 ∧ p.2=m := by
  induction L with
  | nil => simp [finiteSamplingListWeight]
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have ht (p : SamplingAtom E) (hp : p∈L) := hL p (List.mem_cons_of_mem _ hp)
    have H (S : List (SamplingAtom E)) (H : ∀ p∈S,0≤p.1) :
        0≤finiteSamplingListWeight m S := by
      induction S with
      | nil => exact le_rfl
      | cons p T ih =>
        exact add_nonneg (ite_nonneg (H p List.mem_cons_self) le_rfl)
          (ih (fun a ha=>H a (List.mem_cons_of_mem _ ha)))
    have hn := H L ht
    rw [finiteSamplingListWeight]
    by_cases hm : a.2=m
    · simp only [if_pos hm]
      constructor
      · intro h
        by_cases hp : 0<a.1
        · exact ⟨a,List.mem_cons_self, hp,hm⟩
        · have hz : a.1=0 := le_antisymm (le_of_not_gt hp) ha
          rw [hz,zero_add] at h
          obtain ⟨p,hp,hPos,hEq⟩ := (ih ht).mp h
          exact ⟨p,List.mem_cons_of_mem _ hp,hPos,hEq⟩
      · rintro ⟨p,hp,hPos,hEq⟩
        rcases List.mem_cons.mp hp with rfl|hp
        · exact add_pos_of_pos_of_nonneg hPos hn
        · exact add_pos_of_nonneg_of_pos ha ((ih ht).mpr ⟨p,hp,hPos,hEq⟩)
    · simp only [if_neg hm,zero_add]
      constructor
      · intro H
        obtain ⟨p,hp,hPos,hEq⟩ := (ih ht).mp H
        exact ⟨p,List.mem_cons_of_mem _ hp,hPos,hEq⟩
      · rintro ⟨p,hp,hPos,hEq⟩
        rcases List.mem_cons.mp hp with rfl|hp
        · exact (hm hEq).elim
        · exact (ih ht).mpr ⟨p,hp,hPos,hEq⟩

theorem sampling_sparse_support_exact (L : List (SamplingAtom E)) (hL : ∀ p∈L,0≤p.1) :
    samplingSparseSupport L=samplingSupportList (actualSamplingListLaw L) := by
  classical
  ext m
  simp only [samplingSparseSupport,Finset.mem_image,List.mem_toFinset,List.mem_filter,
    decide_eq_true_eq,samplingSupportList,Finset.mem_filter,Finset.mem_univ,true_and]
  have H : 0<actualSamplingListLaw L m ↔ 0<finiteSamplingListWeight m L := by
    unfold actualSamplingListLaw
    exact Rat.cast_pos
  rw [H,sampling_positive_list_weight_iff L hL m]
  simp only [and_assoc]

end

#print axioms sampling_sparse_support_exact
end FKS
