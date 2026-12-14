import Suite.RankV10LiteralFullOneSided
import Suite.RankV10ActualOldPrimedGramProductFree
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5300000
/-- The literal original 3 by n product-free rank-n+1 core has product-free primed Gram range, without geometric certificates. -/
theorem literal_three_by_n_product_free_primed_range
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (hA : Module.finrank ℂ A=3)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (hspanC : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ B) => C (d p.1) (e p.2)))=⊤)
    (hspanCp : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ B) => Cp (d p.1) (e p.2)))=⊤)
    (M : Matrix (Fin 3×Fin (Module.finrank ℂ B)) (Fin 3×Fin (Module.finrank ℂ B)) ℂ)
    (hM : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ B) => C (d p.1) (e p.2)))
    (hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ B+1)
    (free : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ B)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ B) => a p.1*b p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ B) => a p.1*b p.2)∉LinearMap.range M.mulVecLin)
    : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ B)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ B) => a p.1*b p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ B) => a p.1*b p.2)∉LinearMap.range (partialFirst M).mulVecLin := by
  classical
  have hE : Module.finrank ℂ E=Module.finrank ℂ B+1 := by
    rw [hM,matrix_gram_range_finrank_eq_column_span,hspanC,finrank_top] at hrank
    exact hrank
  have H := literal_three_by_n_product_free_birank C (fun a => Cp a) g hA fullA fullB d e hspanC hspanCp M hM hrank free
  have hp : partialFirst M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ B) => Cp (d p.1) (e p.2)) := by
    rw [hM]
    ext i j
    exact (g (d i.1) (d j.1) (e i.2) (e j.2)).symm
  have hEp : Module.finrank ℂ E'=Module.finrank ℂ B+1 := by
    rwa [hp,matrix_gram_range_finrank_eq_column_span,hspanCp,finrank_top] at H
  have htwo (b : B) (hb : b≠0) :=
    product_free_range_excludes_nonzero_rank_one_second_slices C (fun a b => Cp a b) g d e M hM free fullB b hb
  obtain ⟨t,x,hx,hx',hK,hSmall,hAll,count⟩ :=
    old_three_row_source_zero_labels_with_exact_count C (fun a b => Cp a b) g hA hE htwo fullA
  have full : gramSpan C ⊤ ⊤=⊤ := by rwa [gramSpan_top_eq_basis_rectangle_span C d e]
  have hPair (i j : t) (hij : i≠j) : LinearIndependent ℂ (![x i,x j] : Fin 2 → A) := by
    apply LinearIndependent.pair_iff.mpr
    intro a b H
    have hb : b=0 := by
      by_contra hz
      apply hx' i j hij
      refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹*a),?_⟩
      have h' := congrArg (fun t : A => b⁻¹ • t) (eq_neg_of_add_eq_zero_right H)
      simpa only [smul_neg,smul_smul,inv_mul_cancel₀ hz,one_smul,neg_smul] using h'.symm
    refine ⟨?_,hb⟩
    simp only [hb,zero_smul,add_zero,smul_eq_zero] at H
    exact H.resolve_right (hx i)
  have hProjective (i j : t) (a b : ℂ) (ha : a≠0) (hb : b≠0) (H : a • x i=b • x j) : i=j := by
    by_contra hij
    exact ha ((LinearIndependent.pair_iff.mp (hPair i j hij)) a (-b)
      (by rw [H,neg_smul,add_neg_cancel])).1
  have hCross (i j : t) (hij : i≠j) : Module.finrank ℂ (LinearMap.range
     ((gramSpan C ⊤ (LinearMap.ker (C (x j)))).orthogonalProjection.toLinearMap.comp
      (gramSpan C ⊤ (LinearMap.ker (C (x i)))).subtype))≤1 := by
    obtain ⟨k,hk⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have H := actual_old_zero_fiber_cross_projection_rank_le_one C (fun a b => Cp a b) g k hE htwo
      (by rw [hk]; exact hK j) (x i) (by rw [hk]; exact hx' j i hij.symm)
    dsimp only at H
    rwa [hk] at H
  let LK (j : t) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  have hDim (j : t) : Module.finrank ℂ (LK j)=Module.finrank ℂ (LinearMap.ker (C (x j)))+1 := by
    obtain ⟨k,hk⟩ := actual_old_label_extends_to_first_basis_coordinate hA (x j) (hx j)
    have H := three_by_n_zero_component_image_dimension C (fun a b => Cp a b) g k hE htwo (by rw [hk]; exact hK j)
    rwa [hk] at H
  have hCount : (∑ j,(Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (x j))))).choose 2)=(Module.finrank ℂ E).choose 2 := by
    change (∑ j,(Module.finrank ℂ (LK j)).choose 2)=_
    simpa only [hDim,hE] using count
  have hLine P hP := actual_finite_projective_zero_line_nullity_mass_bound C hE x hx hProjective hAll P hP
  have inj : ∃ u,Function.Injective (C u) := by
    let T := insert (⊥:Submodule ℂ A) (Finset.univ.image (fun j => Submodule.span ℂ {x j}))
    have hT : ∀ K∈T,K≠⊤ := by
      intro K hK H
      rcases Finset.mem_insert.mp hK with rfl|hK
      · have H' := congrArg (fun Z : Submodule ℂ A=>Module.finrank ℂ Z) H
        change Module.finrank ℂ (⊥:Submodule ℂ A)=Module.finrank ℂ (⊤:Submodule ℂ A) at H'
        rw [finrank_bot,finrank_top,hA] at H'
        omega
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hK
        have H' := finrank_span_singleton (K:=ℂ) (hx j)
        rw [hj,H,finrank_top,hA] at H'
        omega
    obtain ⟨u,hu⟩ := exists_avoiding_finset_proper_complex_submodules T hT
    have hu0 : u≠0 := fun H => hu _ (Finset.mem_insert_self ..) (by simp [H])
    refine ⟨u,?_⟩
    apply Classical.byContradiction
    intro H
    obtain ⟨j,hj⟩ := hAll u hu0 H
    exact hu _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hj
  have hStrict := actual_crossed_gram_old_core_strict_norm C (fun a b => Cp a b) g hA hE htwo x hx hx'
      hPair hK hSmall hLine hCross hCount d e Module.finrank_pos inj full (by simpa only [hM] using free)
  have freep := actual_old_primed_gram_product_free_from_strict_projectors C Cp g hA hE hEp Module.finrank_pos htwo x hx hx'
    hProjective hAll hK hSmall count hStrict d e

  simpa only [hp] using freep
#print axioms literal_three_by_n_product_free_primed_range
end PPTRank
