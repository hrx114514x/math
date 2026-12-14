import Suite.RankV10ActualProjectedInnerOldTwo

namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder BigOperators
set_option maxHeartbeats 4200000

/-- On a genuine effective two-first crossed Gram family, even when the
displayed old first domain is bigger, select two real old spanning rows
from the first map's range. Their conjugate-valued primed rows span the
same true old primed output. The actual projected added row preserves
norm, by the proved raw Option-adjoined two-first comparison. -/
theorem actual_inner_projection_norm_eq_of_effective_old_two
    {A B E E' J : Type 0} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (D : B→ₗ[ℂ] E) (Dp : B→ₗ[ℂ] E')
    (mixed : ∀ a b t,⟪Cp a b,Dp t⟫_ℂ=⟪D b,C a t⟫_ℂ)
    (dimA : Module.finrank ℂ (LinearMap.range C)=2)
    (dimE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (spanE : gramSpan C ⊤ ⊤=⊤)
    (spanP : primedOldSpan (fun a b=>Cp a b) (⊤ : Submodule ℂ A)=⊤)
    (full : ∀ b : B,(∀ a,C a b=0)→b=0)
    (b : Basis J ℂ B)
    (pos : (actualGramMatrix (fun j=>D (b j))-actualGramMatrix (fun j=>Dp (b j))).PosSemidef) :
    ∀ t : B,‖D t‖^2=‖Dp t‖^2 := by
  classical
  let R := LinearMap.range C
  let e := Module.finBasisOfFinrankEq ℂ R dimA
  choose lift hLift using (fun i : Fin 2 => (e i).property)
  let c (i : Fin 2) (j : J) := C (lift i) (b j)
  let cp (i : Fin 2) (j : J) := Cp (lift i) (b j)
  have reprRow (a : A) (t : B) :
      C a t=∑ i,(e.repr (⟨C a,⟨a,rfl⟩⟩ : R)) i • C (lift i) t := by
    have H := congrArg (fun z : R=>(z:B→ₗ[ℂ] E) t) (e.sum_repr (⟨C a,⟨a,rfl⟩⟩ : R))
    change ((∑ i,e.repr (⟨C a,⟨a,rfl⟩⟩ : R) i • e i : R):B→ₗ[ℂ] E) t=C a t at H
    simp only [Submodule.coe_sum,Submodule.coe_smul,LinearMap.sum_apply,LinearMap.smul_apply] at H
    simpa only [←hLift] using H.symm
  obtain ⟨hsub,hsmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b=>Cp a b) g
  have hAdd (x y : A) (z : B) : Cp (x+y) z=Cp x z+Cp y z := by
    have H := hsub (x+y) y z
    change Cp ((x+y)-y) z=Cp (x+y) z-Cp y z at H
    rw [add_sub_cancel_right] at H
    exact (eq_sub_iff_add_eq.mp H).symm
  have hZero (z : B) : Cp 0 z=0 := (paired_zeros g 0 z).mp (by simp)
  have hSum (S : Finset (Fin 2)) (q : Fin 2→A) (z : B) :
      Cp (∑ i∈S,q i) z=∑ i∈S,Cp (q i) z := by
    induction S using Finset.induction_on with
    | empty => simp [hZero]
    | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,hAdd,ih]
  have reprPrimed (a : A) (t : B) :
      Cp a t=∑ i,star ((e.repr (⟨C a,⟨a,rfl⟩⟩ : R)) i) • Cp (lift i) t := by
    let l := fun i=>(e.repr (⟨C a,⟨a,rfl⟩⟩ : R)) i
    let x := ∑ i,l i • lift i
    have hc : C (a-x) t=0 := by
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero,reprRow a t]
      simp [x,l,map_sum,map_smul]
    have HP := (paired_zeros g (a-x) t).mp hc
    rw [hsub,sub_eq_zero] at HP
    rw [HP]
    change Cp (∑ i,l i • lift i) t=_
    rw [hSum]
    simp_rw [hsmul]
    rfl
  have spanC : Submodule.span ℂ (Set.range fun p : Fin 2×J=>c p.1 p.2)=⊤ := by
    rw [←spanE]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact Submodule.subset_span ⟨lift i,Submodule.mem_top,b j,Submodule.mem_top,rfl⟩
    · rintro _ ⟨a,_,t,_,rfl⟩
      rw [reprRow]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      rw [←b.sum_repr t,map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  have spanCp : Submodule.span ℂ (Set.range fun p : Fin 2×J=>cp p.1 p.2)=⊤ := by
    rw [←spanP]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact Submodule.subset_span ⟨lift i,Submodule.mem_top,b j,rfl⟩
    · rintro _ ⟨a,_,t,rfl⟩
      change Cp a t ∈ _
      rw [reprPrimed]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      rw [←b.sum_repr t,map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  have oldRank : Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : Fin 2×J=>c p.1 p.2)).mulVecLin)=Fintype.card J+1 := by
    rw [matrix_gram_range_finrank_eq_column_span,spanC,finrank_top,dimE,Module.finrank_eq_card_basis b]
  have oldFull (x : J→ℂ) (hx : ∀ i, (∑ j,x j•c i j)=0) : x=0 := by
    let y := ∑ j,x j•b j
    have h (a : A) : C a y=0 := by
      rw [reprRow]
      apply Finset.sum_eq_zero
      intro i _
      have H : C (lift i) y=0 := by
        simp only [y,map_sum,map_smul]
        exact hx i
      rw [H,smul_zero]
    have H := full y h
    apply b.equivFun.symm.injective
    rw [map_zero,Basis.equivFun_symm_apply]
    exact H
  have Hr := actual_projected_inner_norm_eq_of_old_two c cp (fun j=>D (b j)) (fun j=>Dp (b j))
    (fun i i' j j'=>g (lift i) (lift i') (b j) (b j')) (fun i j k=>mixed (lift i) (b j) (b k))
    spanCp pos (by simp) oldFull oldRank (fun j=>by rw [spanC]; exact Submodule.mem_top)
  intro t
  have H := Hr (fun j=>b.repr t j)
  simpa only [←map_smul,←map_sum,b.sum_repr] using H

end PPTRank

#print axioms PPTRank.actual_inner_projection_norm_eq_of_effective_old_two
