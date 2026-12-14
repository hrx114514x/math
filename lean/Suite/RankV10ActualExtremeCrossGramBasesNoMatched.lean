import Suite.RankV10ExtremeImpliesLiteralEdge
import Suite.RankCompression
namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 400000

/-- Transfer the already-verified literal edge consequence of
extremality from chosen coordinates to the original Gram maps. -/
theorem actual_extreme_cross_gram_bases_no_matched_rows
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b) := by
  let U (i : I) (j : J) : E := C (a i) (b j)
  let Up (i : I) (j : J) : E' := Cp (a i) (b j)
  have H : CrossGram U Up := fun i j k l => g (a i) (a j) (b k) (b l)
  have hEdge : LiteralPPTEdge X :=
    literal_extreme_crossed_gram_is_edge_of_rank_ge_two U Up H X hX extreme hRank
  exact literal_ppt_edge_excludes_matched_product_rows C Cp g a b X hX hEdge

#print axioms actual_extreme_cross_gram_bases_no_matched_rows
/-- Calculate the true top surplus of an exact Gram realization from
its finite basis columns and its full second support. -/
theorem actual_top_surplus_eq_ambient_surplus_on_bases
    {A B E I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (hSpan : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=⊤)
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (d : ℕ) (hE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    surplus C ⊤=d := by
  have hFull : gramSpan C ⊤ ⊤=⊤ := by
    have hSpanTo : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))≤
        gramSpan C ⊤ ⊤ := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,rfl⟩
      exact Submodule.subset_span ⟨a i.1,Submodule.mem_top,b i.2,Submodule.mem_top,rfl⟩
    rw [hSpan] at hSpanTo
    exact top_unique hSpanTo
  have hZero : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    exact fullB y fun x => mem_zeroFiber.mp hy x Submodule.mem_top
  unfold surplus localRankB
  rw [hFull,finrank_top,hZero,finrank_bot,Nat.sub_zero,hE,Nat.add_sub_cancel_left]

#print axioms actual_top_surplus_eq_ambient_surplus_on_bases
end PPTRank
