import Suite.RankV10RankTwoLargestRectangleHasSurplusOne
import Suite.RankV10RetainedCorePullbackSharpStop
import Suite.RankV10ProductCompression
namespace PPTRank
open scoped InnerProductSpace Matrix
set_option maxHeartbeats 1900000
/-- On an actual retained surplus-two core of first rank at least five,
a first compression cuts the surplus to at most one for at most two
first dimensions, regardless of whether its range contains a product. -/
theorem actual_surplus_two_core_loses_at_most_two_first_directions
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (hA : 5≤Module.finrank ℂ A)
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (hFull : gramSpan C ⊤ ⊤=⊤)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (secondTwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ U : Submodule ℂ A,Module.finrank ℂ A≤Module.finrank ℂ U+2 ∧ surplus C U≤1 := by
  classical
  let X := actualGramMatrix (fun p : I×J => C (a p.1) (b p.2))
  have hf : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=
      gramSpan C ⊤ ⊤ := by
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
  by_cases free : ∀ x : I→ℂ,∀ y : J→ℂ,(fun p : I×J => x p.1*y p.2)≠0 →
      (fun p : I×J => x p.1*y p.2)∉LinearMap.range X.mulVecLin
  · have hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ B+2 := by
      dsimp [X]
      rw [matrix_gram_range_finrank_eq_column_span,hf,hFull,finrank_top,hE]
    obtain ⟨U,hU,hSurp⟩ := literal_product_free_surplus_two_large_first_exact_descent
      C Cp g fullA fullB hA a b X rfl (hf.trans hFull) hr free
    exact ⟨U,by omega,by omega⟩
  · push_neg at free
    obtain ⟨x,y,hne,hr⟩ := free
    obtain ⟨l,hl,_ ,hW⟩ := product_in_range_compresses_PPT_surplus C
      (fun a y => Cp a y) g a b x y hne hr hFull secondTwo
    have hV : zeroFiber C ⊤=⊥ := by
      refine le_antisymm ?_ bot_le
      intro b hb
      rw [Submodule.mem_bot]
      exact fullB b fun a => mem_zeroFiber.mp hb a Submodule.mem_top
    have hTop : surplus C ⊤=2 := by
      unfold surplus localRankB
      rw [hFull,finrank_top,hV,finrank_bot,Nat.sub_zero,hE,Nat.add_sub_cancel_left]
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    exact ⟨LinearMap.ker l,by omega,by omega⟩

#print axioms actual_surplus_two_core_loses_at_most_two_first_directions
/-- Sharp Stop(2) for a literal retained core once the harmless
pure/unused directions have been removed and the already-required
surplus-at-most-one stopping law is available. -/
theorem literal_surplus_two_sharp_stop_from_large_retained_core
    {A B E T J E₁ E₂ I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup J] [NormedSpace ℂ J] [FiniteDimensional ℂ J]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (D : T→ₗ[ℂ] J→ₗ[ℂ] E₁)
    (Dp : T→ₛₗ[starRingEnd ℂ] J→ₗ[ℂ] E₂)
    (g : CrossGram (fun x y => D x y) (fun x y => Dp x y))
    (U : Submodule ℂ A) (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (d : ℕ) (stop : ∀ W : Submodule ℂ A,surplus C W≤1→Module.finrank ℂ W≤d)
    (preserve : ∀ V : Submodule ℂ T,surplus C ((V.comap f).map U.subtype)=surplus D V)
    (fullT : ∀ x,(∀ y,D x y=0)→x=0) (fullJ : ∀ y,(∀ x,D x y=0)→y=0)
    (hT : 5≤Module.finrank ℂ T)
    (e : Basis I₀ ℂ T) (b : Basis J₀ ℂ J)
    (spanD : gramSpan D ⊤ ⊤=⊤)
    (dimE₁ : Module.finrank ℂ E₁=Module.finrank ℂ J+2)
    (secondTwo : ∀ y : J,y≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip y))) :
    Module.finrank ℂ U≤d+2 := by
  obtain ⟨V,hV,hSurp⟩ := actual_surplus_two_core_loses_at_most_two_first_directions
    D Dp g fullT fullJ hT e b spanD dimE₁ secondTwo
  have H := actual_retained_core_pullback_exact_first_codimension f hf V
  have hr : Module.finrank ℂ ((V.comap f).map U.subtype)=Module.finrank ℂ (V.comap f) :=
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective (V.comap f)).finrank_eq.symm
  have hv : surplus C ((V.comap f).map U.subtype)≤1 := by rw [preserve V]; exact hSurp
  have Hs := stop ((V.comap f).map U.subtype) hv
  omega

#print axioms literal_surplus_two_sharp_stop_from_large_retained_core
end PPTRank
