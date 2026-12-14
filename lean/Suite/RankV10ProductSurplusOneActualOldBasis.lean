import Suite.RankV10ExactProductDeletionBudget
import Suite.RankV10ZeroSurplusActualProductBasis

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 2700000

/-- In an actual rank-(q+1) crossed-Gram core with no small second
slice, a product in its range cuts out a genuine first hyperplane
whose entire Gram span has rank q and whose true full second support
has an orthonormal pure basis. -/
theorem product_surplus_one_has_actual_pure_old_hyperplane
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (dimE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis I ℂ (⊤ : Submodule ℂ A)) (f : Basis J ℂ B)
    (x : I→ℂ) (y : J→ℂ) (hn : (fun ij : I×J => x ij.1*y ij.2)≠0)
    (hr : (fun ij : I×J => x ij.1*y ij.2)∈
      LinearMap.range (actualGramMatrix (fun ij : I×J=> C (e ij.1) (f ij.2))).mulVecLin) :
    ∃ (W : Submodule ℂ A) (b : Basis (Fin (Module.finrank ℂ B)) ℂ B)
      (v : Fin (Module.finrank ℂ B)→ E)
      (l : Fin (Module.finrank ℂ B)→W→ₗ[ℂ]ℂ),
      Module.finrank ℂ W+1=Module.finrank ℂ A ∧ zeroFiber C W=⊥ ∧
      Module.finrank ℂ (gramSpan C W ⊤)=Module.finrank ℂ B ∧
      Orthonormal ℂ v ∧ (∀ i,l i≠0) ∧ ∀ i (u : W),C u (b i)=l i u•v i := by
  classical
  have topTwo (b : B) (hb : b≠0) :
      2≤Module.finrank ℂ (LinearMap.range ((C.comp (⊤ : Submodule ℂ A).subtype).flip b)) := by
    have E : LinearMap.range ((C.comp (⊤ : Submodule ℂ A).subtype).flip b) =
        LinearMap.range (C.flip b) := by
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u,rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩
    rw [E]
    exact htwo b hb
  obtain ⟨W,_,wd,hW,hstep,_⟩ :=
    product_in_compression_range_exact_dimension_surplus_step C Cp g ⊤ e f x y hn hr topTwo
  have bound : Module.finrank ℂ (gramSpan C ⊤ ⊤)≤Module.finrank ℂ B+1 := by
    rw [←dimE,←finrank_top (R:=ℂ) (M:=E)]
    exact Submodule.finrank_mono le_top
  have lower := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp g) W
  have secondEq : localRankB C W=Module.finrank ℂ B := by
    unfold localRankB
    rw [hW,finrank_bot,Nat.sub_zero]
  rw [secondEq] at lower
  have dimW : Module.finrank ℂ (gramSpan C W ⊤)=Module.finrank ℂ B := by omega
  let D : W→ₗ[ℂ] B→ₗ[ℂ] E := C.comp W.subtype
  have gD : CrossGram (fun a b => D a b) (fun a b => Cp a b) := fun a c d e=>g a c d e
  have full : ∀ b, (∀ a : W,D a b=0) → b=0 := by
    intro b hb
    have hm : b∈zeroFiber C W := mem_zeroFiber.mpr (fun a ha=>hb ⟨a,ha⟩)
    rwa [hW,Submodule.mem_bot] at hm
  have image : gramSpan D ⊤ ⊤=gramSpan C W ⊤ := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨a,_,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,a.2,b,Submodule.mem_top,rfl⟩
    · rintro _ ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨⟨a,ha⟩,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  obtain ⟨b,v,l,ho,hl,prod⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis (A:=↥W) (B:=B) D
      (fun a b => Cp a b) gD full (image.symm ▸ dimW)
  exact ⟨W,b,v,l,wd.trans (finrank_top ℂ A),hW,dimW,ho,hl,prod⟩

end PPTRank

#print axioms PPTRank.product_surplus_one_has_actual_pure_old_hyperplane
