import Suite.RankV10LiteralThreeByNBirank
import Suite.RankV10ActualRankNSuccOneSidedRigidity
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5500000
/-- The actual finite projective zeros and exact Chern count in the
form required by projected-row rigidity. -/
theorem old_three_row_source_zero_labels_with_exact_count
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) :
    ∃ t : Finset (Fin 2→ℂ), ∃ x : t→A,
      (∀ i,x i≠0) ∧ (∀ i j,i≠j → x j∉Submodule.span ℂ {x i}) ∧
      (∀ i,LinearMap.ker (C (x i))≠⊥) ∧
      (∀ i,Module.finrank ℂ (LinearMap.ker (C (x i)))<Module.finrank ℂ B) ∧
      (∀ a,a≠0 → ¬Function.Injective (C a) → ∃ j,a∈Submodule.span ℂ {x j}) ∧
      (∑ i,(Module.finrank ℂ (LinearMap.ker (C (x i)))+1).choose 2)=(Module.finrank ℂ B+1).choose 2 := by
  classical
  obtain ⟨L,a,d,t,hL,hInf,hList,hSum⟩ :=
    actual_old_crossed_gram_chart_has_exact_multiplicity C Cp g hA hE htwo
  let x (i : t) := a+(d i.1:A)
  have hNorm (i : t) : L (x i)=1 := by
    change L (a+(d i.1:A))=1
    rw [map_add,hL,show L (d i.1:A)=0 from (d i.1).2,add_zero]
  refine ⟨t,x,?_,?_,?_,?_,?_,hSum⟩
  · intro i H
    have G := hNorm i
    rw [H,map_zero] at G
    exact zero_ne_one G
  · intro i j hij H
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp H
    have hh := congrArg L hr
    rw [map_smul,smul_eq_mul,hNorm i,hNorm j,mul_one] at hh
    rw [hh,one_smul] at hr
    apply hij
    apply Subtype.ext
    apply d.injective
    apply Subtype.ext
    exact add_left_cancel hr
  · intro i hi
    obtain ⟨y,hy,h⟩ := (hList i.1).mp i.2
    have hyK : y∈LinearMap.ker (C (x i)) := h
    rw [hi,Submodule.mem_bot] at hyK
    exact hy hyK
  · intro i
    have hn : LinearMap.ker (C (x i))≠⊤ := by
      intro H
      have hh := fullA (x i) (fun b => (show b∈LinearMap.ker (C (x i)) from H.symm ▸ Submodule.mem_top))
      have hh' := hNorm i
      rw [hh,map_zero] at hh'
      exact zero_ne_one hh'
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hn)
  · intro y hy hn
    obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun H => hn (LinearMap.ker_eq_bot.mp H))
    have hLy : L y≠0 := fun H => hInf y b hy hb0 H hb
    let z := (L y)⁻¹ • y
    have hz : L z=1 := by change L ((L y)⁻¹ • y)=1; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hLy]
    let q : Fin 2→ℂ := d.symm ⟨z-a,by rw [LinearMap.mem_ker,map_sub,hz,hL,sub_self]⟩
    have hq : a+(d q:A)=z := by
      change a+(d (d.symm _):A)=z
      rw [d.apply_symm_apply]
      change a+(z-a)=z
      abel
    have hT : q∈t := by
      apply (hList q).mpr
      refine ⟨b,hb0,?_⟩
      have H : C y b=0 := hb
      rw [hq,show z=(L y)⁻¹ • y from rfl,map_smul,LinearMap.smul_apply,H,smul_zero]
    refine ⟨⟨q,hT⟩,Submodule.mem_span_singleton.mpr ⟨L y,?_⟩⟩
    change L y • (a+(d q:A))=y
    rw [hq,show z=(L y)⁻¹ • y from rfl,smul_smul,mul_inv_cancel₀ hLy,one_smul]
#print axioms old_three_row_source_zero_labels_with_exact_count

/-- Original three-by-n one-sided rigidity at matrix rank n+1,
using only literal full supports and product-free range. All listed
zero geometry and the paired rank are proved internally. -/
theorem literal_three_by_n_product_free_projected_one_sided_rigidity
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
    (D : B→ₗ[ℂ] E) (Dp : B→E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ) :
    ∃ u : A, (∀ v,D v=C u v) ∧ (∀ v,Dp v=Cp u v) := by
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
  apply actual_rank_n_succ_one_sided_rigidity C Cp g hA hE hEp htwo x hx hx' hK hSmall hAll count d e
    Module.finrank_pos full (by simpa only [hM] using free) D Dp mix
#print axioms literal_three_by_n_product_free_projected_one_sided_rigidity
end PPTRank
