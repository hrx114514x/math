import Suite.RankV10InnerSameFirstRankComparison

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

theorem actual_primed_span_eq_basis_rectangle
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (a : Basis I ℂ A) (b : Basis J ℂ B) :
    primedOldSpan (fun a b=>Cp a b) (⊤ : Submodule ℂ A)=
      Submodule.span ℂ (Set.range fun p : I×J=>Cp (a p.1) (b p.2)) := by
  classical
  let S := Submodule.span ℂ (Set.range fun p : I×J=>Cp (a p.1) (b p.2))
  obtain ⟨hSub,hSmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b=>Cp a b) g
  have hAdd (x y : A) (z : B) : Cp (x+y) z=Cp x z+Cp y z := by
    have H := hSub (x+y) y z
    change Cp ((x+y)-y) z=Cp (x+y) z-Cp y z at H
    rw [add_sub_cancel_right] at H
    exact (eq_sub_iff_add_eq.mp H).symm
  have hZero (z : B) : Cp 0 z=0 := (paired_zeros g 0 z).mp (by simp)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,_,y,rfl⟩
    have hB (i : I) : Cp (a i) y∈S := by
      rw [←b.sum_repr y,map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨(i,j),rfl⟩)
    change Cp x y∈S
    rw [←a.sum_repr x]
    generalize (Finset.univ : Finset I)=F
    induction F using Finset.induction_on with
    | empty => simp [hZero]
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi,hAdd]
      apply S.add_mem _ ih
      rw [show Cp (a.repr x i • a i) y=star (a.repr x i) • Cp (a i) y from hSmul _ _ _]
      exact S.smul_mem _ (hB i)
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.subset_span ⟨a i,Submodule.mem_top,b j,rfl⟩

theorem actual_partial_matrix_rank_eq_primed_span
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (a : Basis I ℂ A) (b : Basis J ℂ B) :
    Module.finrank ℂ (LinearMap.range (partialFirst
      (actualGramMatrix (fun p : I×J=>C (a p.1) (b p.2)))).mulVecLin)=
      Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) (⊤ : Submodule ℂ A)) := by
  have he : partialFirst (actualGramMatrix (fun p : I×J=>C (a p.1) (b p.2))) =
      actualGramMatrix (fun p : I×J=>Cp (a p.1) (b p.2)) := by
    ext i j
    exact (g (a i.1) (a j.1) (b i.2) (b j.2)).symm
  rw [he,matrix_gram_range_finrank_eq_column_span,actual_primed_span_eq_basis_rectangle C Cp g a b]

end PPTRank

#print axioms PPTRank.actual_partial_matrix_rank_eq_primed_span
