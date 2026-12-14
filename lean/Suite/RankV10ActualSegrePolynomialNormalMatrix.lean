import Suite.RankV10CleanSegreChartFactorization
import Mathlib.Algebra.MvPolynomial.Funext
namespace PPTRank
open scoped BigOperators

/-- Actual polynomial normal coefficient on one row of the affine Segre
chart. The normal coordinate j can move either or both factors; tangent
coordinates move only within the given second-side zero fiber. -/
noncomputable def actualSegreNormalCoefficient
    {U V E K T : Type*} [Fintype K] [Fintype T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (F : U→ₗ[ℂ] V→ₗ[ℂ] E) (l : E→ₗ[ℂ] ℂ)
    (x : U) (y : V) (a : K→U) (b : K→V) (v : T→V) (j : K) : MvPolynomial (K⊕T) ℂ :=
  MvPolynomial.C (l (F (a j) y+F x (b j))) +
    (∑ k, MvPolynomial.X (Sum.inl k)*MvPolynomial.C (l (F (a j) (b k)))) +
    ∑ k,MvPolynomial.X (Sum.inr k)*MvPolynomial.C (l (F (a j) (v k)))

/-- Evaluation at the origin really gives the actual normal Jacobian. -/
theorem actual_segre_normal_coefficient_eval_origin
    {U V E K T : Type*} [Fintype K] [Fintype T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (F : U→ₗ[ℂ] V→ₗ[ℂ] E) (l : E→ₗ[ℂ] ℂ)
    (x : U) (y : V) (a : K→U) (b : K→V) (v : T→V) (j : K) :
    MvPolynomial.eval 0 (actualSegreNormalCoefficient F l x y a b v j)=l (F (a j) y+F x (b j)) := by
  simp [actualSegreNormalCoefficient,map_sum,MvPolynomial.eval_X,MvPolynomial.eval_C]

/-- Exact evaluation of the factored polynomial is the original
bilinear affine-chart section: no unproved equality of ideal generators. -/
theorem actual_segre_polynomial_factored_normal_evaluates_original
    {U V E K T : Type*} [Fintype K] [Fintype T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (F : U→ₗ[ℂ] V→ₗ[ℂ] E) (l : E→ₗ[ℂ] ℂ)
    (x : U) (y : V) (a : K→U) (b : K→V) (v : T→V)
    (hz : F x y=0) (ht : ∀ k,F x (v k)=0) (z : K⊕T→ℂ) :
    MvPolynomial.eval z (∑ j,MvPolynomial.X (Sum.inl j) * actualSegreNormalCoefficient F l x y a b v j)=
      l (F (x+∑ j,z (Sum.inl j) • a j)
        (y+(∑ j,z (Sum.inl j) • b j)+∑ j,z (Sum.inr j) • v j)) := by
  classical
  let Y := y+(∑ j,z (Sum.inl j) • b j)+∑ j,z (Sum.inr j) • v j
  have hY : F x Y=∑ j,z (Sum.inl j) • F x (b j) := by
    dsimp [Y]
    simp only [map_add,map_sum,map_smul,hz,ht,smul_zero,Finset.sum_const_zero,add_zero,zero_add]
  have hX : F (x+∑ j,z (Sum.inl j) • a j) Y=
      (∑ j,z (Sum.inl j) • F x (b j)) + ∑ j,z (Sum.inl j) • F (a j) Y := by
    rw [F.map_add,LinearMap.add_apply,hY,map_sum,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply]
  change _=l (F (x+∑ j,z (Sum.inl j) • a j) Y)
  rw [hX]
  simp only [map_add,map_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,MvPolynomial.eval_X]
  simp only [map_smul,smul_eq_mul,actualSegreNormalCoefficient,map_add,map_sum,map_mul,
    MvPolynomial.eval_X,MvPolynomial.eval_C]
  dsimp [Y]
  simp only [map_add,map_sum,map_smul,smul_eq_mul]
  ring

#print axioms actual_segre_normal_coefficient_eval_origin
#print axioms actual_segre_polynomial_factored_normal_evaluates_original
end PPTRank
