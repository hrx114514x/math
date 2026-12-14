import Suite.RankV10ProductSurplusOneActualOldBasis
import Suite.RankV10FirstHyperplaneCoordinates
import Suite.RankV10CodimOneFromPureOldBasis

namespace PPTRank
open scoped Matrix InnerProductSpace

/-- Literal product-containing rank-(q+1) core in first rank at least
three. Under the absence of rank-one opposite slices, its actual
Gram coordinates give an exact length-(q+1) pure expansion. -/
theorem product_containing_surplus_one_has_exact_orthonormal_product_rows
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (dimA : 3≤Module.finrank ℂ A)
    (dimE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis I ℂ (⊤ : Submodule ℂ A)) (f : Basis J ℂ B)
    (x : I→ℂ) (y : J→ℂ) (hn : (fun ij : I×J => x ij.1*y ij.2)≠0)
    (hr : (fun ij : I×J => x ij.1*y ij.2)∈
      LinearMap.range (actualGramMatrix (fun ij : I×J=> C (e ij.1) (f ij.2))).mulVecLin)
    (CpLin : A→B→ₗ[ℂ] E') (hCp : ∀ a b,CpLin a b=Cp a b) :
    ∃ (w : OrthonormalBasis (Fin (Module.finrank ℂ B+1)) ℂ E)
      (p : Fin (Module.finrank ℂ B+1)→A→ₗ[ℂ]ℂ)
      (q : Fin (Module.finrank ℂ B+1)→B→ₗ[ℂ]ℂ),
      ∀ i a b,⟪w i,C a b⟫_ℂ=p i a*q i b := by
  have gp : CrossGram (fun a b=>C a b) (fun a b=>CpLin a b) := by
    intro a c b d
    change ⟪CpLin a b,CpLin c d⟫_ℂ=⟪C c b,C a d⟫_ℂ
    rw [hCp,hCp]
    exact g a c b d
  obtain ⟨U,oldB,v,l,du,zv,ds,hnv,hnl,hod⟩ :=
    product_surplus_one_has_actual_pure_old_hyperplane C Cp g dimE htwo e f x y hn hr
  obtain ⟨h,α,β,_,split⟩ := first_hyperplane_has_actual_linear_coordinates U du
  have two : 2≤Module.finrank ℂ U := by omega
  have noOne (b : B) (hb : b≠0) : Module.finrank ℂ (LinearMap.range (C.flip b))≠1 := by
    have H:=htwo b hb
    omega
  exact actual_codim_one_from_full_pure_old_basis C CpLin gp U h α β split two fullA noOne
    oldB l v hnv hnl (fun u i=>hod i u) zv ds dimE

end PPTRank

#print axioms PPTRank.product_containing_surplus_one_has_exact_orthonormal_product_rows
