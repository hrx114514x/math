import Suite.RankV10LiteralThreeByNBirank
import Suite.RankV10ProductContainingActualPrimedRank

namespace PPTRank
open scoped Matrix InnerProductSpace
set_option maxHeartbeats 2200000

/-- Every actual 3-by-q rank-(q+1) core with no rank-one second
slice has primed rank at most q+1. Both the product-free and
the literal product-containing branches are internal Lean deductions. -/
theorem actual_three_by_n_primitive_core_primed_rank_le
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (dA : Module.finrank ℂ A=3) (dE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (two : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (spanC : Submodule.span ℂ (Set.range (fun ij : I×J=>C (e ij.1) (f ij.2)))=⊤)
    (spanCp : Submodule.span ℂ (Set.range (fun ij : I×J=>Cp (e ij.1) (f ij.2)))=⊤) :
    Module.finrank ℂ (LinearMap.range
      (partialFirst (actualGramMatrix (fun ij : I×J=>C (e ij.1) (f ij.2)))).mulVecLin) ≤
        Module.finrank ℂ B+1 := by
  classical
  let M := actualGramMatrix (fun ij : I×J=>C (e ij.1) (f ij.2))
  by_cases free : ∀ (a : I→ℂ) (b : J→ℂ), (fun p : I×J=>a p.1*b p.2)≠0 →
      (fun p : I×J=>a p.1*b p.2)∉LinearMap.range M.mulVecLin
  · have hr : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ B+1 := by
      change Module.finrank ℂ (LinearMap.range (actualGramMatrix _).mulVecLin)=_
      rw [matrix_gram_range_finrank_eq_column_span,spanC,finrank_top,dE]
    exact (literal_three_by_n_product_free_birank C Cp g dA fullA fullB e f spanC spanCp
      M rfl hr free).le
  · push_neg at free
    obtain ⟨x,y,hn,hm⟩ := free
    let ee : Basis I ℂ (⊤:Submodule ℂ A) := e.map Submodule.topEquiv.symm
    have ht (i : I) : (ee i:A)=e i := by simp [ee,Basis.map_apply]
    have hMatch : actualGramMatrix (fun ij : I×J=>C (ee ij.1) (f ij.2))=M := by
      simp only [ht,M]
    have hprod : (fun p : I×J=>x p.1*y p.2)∈ LinearMap.range
      (actualGramMatrix (fun ij : I×J=>C (ee ij.1) (f ij.2))).mulVecLin := by
      rwa [hMatch]
    exact product_containing_surplus_one_actual_primed_rank_le C (fun a b => Cp a b) g fullA
      (by omega) dE two ee f x y hn hprod Cp (fun _ _=>rfl) e

end PPTRank

#print axioms PPTRank.actual_three_by_n_primitive_core_primed_rank_le
