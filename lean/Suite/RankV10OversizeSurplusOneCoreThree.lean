import Suite.RankV10ActualSharpSurplusTwoStop
import Suite.RankV10ProductFreeSurplusOneCoreThree
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace PPTRank
open scoped InnerProductSpace Matrix
set_option maxHeartbeats 3200000

/-- A retained surplus-one core for an oversize old compression
(m≥d+2) is actually product free and has first rank exactly three.
The statement isolates a source saturation branch, not the whole
Stop(1), which also includes m=d+1. -/
theorem oversize_old_surplus_one_effective_core_product_free_three
    {A B E E' T Q S S' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℂ S'] [FiniteDimensional ℂ S']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U : Submodule ℂ A) (hm : d+2≤Module.finrank ℂ U)
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (D : T→ₗ[ℂ] Q→ₗ[ℂ] S) (Dp : T→Q→ₗ[ℂ] S')
    (gd : CrossGram (fun a b => D a b) (fun a b => Dp a b))
    (fullT : ∀ a,(∀ b,D a b=0)→a=0) (fullQ : ∀ b,(∀ a,D a b=0)→b=0)
    (spanD : gramSpan D ⊤ ⊤=⊤) (dimS : Module.finrank ℂ S=Module.finrank ℂ Q+1)
    (secondTwo : ∀ b : Q,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b)))
    (preserve : ∀ V : Submodule ℂ T,surplus C ((V.comap f).map U.subtype)=surplus D V)
    (a : Basis I ℂ T) (b : Basis J ℂ Q)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => D (a p.1) (b p.2))) :
    Module.finrank ℂ T=3 ∧
    ∀ (x : I→ℂ) (y : J→ℂ),(fun p : I×J => x p.1*y p.2)≠0 →
      (fun p : I×J => x p.1*y p.2)∉LinearMap.range X.mulVecLin := by
  classical
  have free (x : I→ℂ) (y : J→ℂ) (hn : (fun p : I×J => x p.1*y p.2)≠0) :
      (fun p : I×J => x p.1*y p.2)∉LinearMap.range X.mulVecLin := by
    intro hp
    rw [hX] at hp
    obtain ⟨l,hl,_,hL⟩ := product_in_range_compresses_PPT_surplus D (fun a b => Dp a b) gd a b x y hn hp spanD secondTwo
    have hZ : zeroFiber D ⊤=⊥ := by
      refine le_antisymm ?_ bot_le
      intro b hb
      rw [Submodule.mem_bot]
      exact fullQ b fun a => mem_zeroFiber.mp hb a Submodule.mem_top
    have hS : surplus D ⊤=1 := by
      unfold surplus localRankB
      rw [spanD,finrank_top,hZ,finrank_bot,Nat.sub_zero,dimS,Nat.add_sub_cancel_left]
    have h0 : surplus D (LinearMap.ker l)=0 := by omega
    let V := (LinearMap.ker l).comap f
    have codim := actual_retained_core_pullback_exact_first_codimension f hf (LinearMap.ker l)
    have hod := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have hx : Module.finrank ℂ (V.map U.subtype)=Module.finrank ℂ V :=
      (Submodule.equivMapOfInjective U.subtype U.subtype_injective V).finrank_eq.symm
    have hZero : surplus C (V.map U.subtype)=0 := (preserve (LinearMap.ker l)).trans h0
    have H : Module.finrank ℂ (V.map U.subtype)≤d :=
      row_exclusion_zero_surplus_old_first_dimension_le_surplus (E':=E') C Cp g fullA fullB
      (V.map U.subtype) hZero noRows d dimE
    change Module.finrank ℂ V+Module.finrank ℂ T=
      Module.finrank ℂ U+Module.finrank ℂ (LinearMap.ker l) at codim
    omega
  have hbasis : Submodule.span ℂ (Set.range (fun p : I×J => D (a p.1) (b p.2)))=
      gramSpan D ⊤ ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact Submodule.subset_span ⟨a i,Submodule.mem_top,b j,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      rw [←a.sum_repr x,←b.sum_repr y]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))
  have hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+1 := by
    rw [hX,matrix_gram_range_finrank_eq_column_span,hbasis,spanD,finrank_top,dimS,
      Module.finrank_eq_card_basis b]
  exact ⟨actual_product_free_surplus_one_core_first_rank_three (E':=S') D Dp gd fullT fullQ
    a b X hX hr dimS free,free⟩

#print axioms oversize_old_surplus_one_effective_core_product_free_three
end PPTRank
