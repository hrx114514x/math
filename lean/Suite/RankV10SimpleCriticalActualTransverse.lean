import Suite.RankV10ProductZeroDifferential
namespace PPTRank
open scoped InnerProductSpace
/-- A simple-simple zero in a critical crossed-Gram pencil is
actually transverse: the product differential surjects. -/
theorem critical_crossed_gram_simple_zero_differential_surjective
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B)
    (x : A) (y : B) (hz : C x y=0)
    (hx : Module.finrank ℂ (LinearMap.ker (C.flip y))=1)
    (hy : Module.finrank ℂ (LinearMap.ker (C x))=1) :
    Function.Surjective (productBilinearDifferential C x y) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hxD := (C.flip y).finrank_range_add_finrank_ker
  have hyD := (C x).finrank_range_add_finrank_ker
  rw [(crossed_gram_product_zero_differential C Cp g x y hz).2]
  omega
#print axioms critical_crossed_gram_simple_zero_differential_surjective
end PPTRank
