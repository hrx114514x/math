import Suite.RankV10NormalCurveIncidence
import Suite.RankV10TrueLocalPencilInterpolation
import Mathlib.Algebra.Polynomial.Identities
namespace PPTRank
open scoped InnerProductSpace BigOperators Polynomial
set_option maxHeartbeats 3300000
/-- The literal normal curve supplies the exact bounded-degree pencil
covector recurrence used by the local one-sided interpolator. -/
theorem actual_normal_curve_supplies_pencil_recursion
    {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup B] [Module ℂ B] {k : ℕ}
    (w : Basis (Fin (k+1)) ℂ E) (U V : B →ₗ[ℂ] E)
    (hCurve : ∀ t : ℂ, normalCurve (fun i => w i) (star t) ∈ (LinearMap.range (U+t • V))ᗮ) :
    ∃ f : E →ₗ[ℂ] Polynomial ℂ, Function.Injective f ∧
      (∀ x, (f x).natDegree≤k) ∧
      (∀ x, f (U x)= -Polynomial.X*f (V x)) ∧
      (∀ t x, (f x).eval t=⟪normalCurve (fun i => w i) (star t),x⟫_ℂ) := by
  classical
  let f : E →ₗ[ℂ] Polynomial ℂ := {
    toFun := fun x => ∑ i : Fin (k+1), Polynomial.monomial (i:ℕ) (⟪w i,x⟫_ℂ)
    map_add' := by
      intro x y
      simp only [inner_add_right,map_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply,Finset.smul_sum,inner_smul_right]
      apply Finset.sum_congr rfl
      intro i _
      exact (Polynomial.smul_monomial a (i:ℕ) ⟪w i,x⟫_ℂ).symm }
  have hCoeff (x : E) (i : Fin (k+1)) : (f x).coeff i=⟪w i,x⟫_ℂ := by
    change (∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (⟪w j,x⟫_ℂ)).coeff (i:ℕ)=_
    rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_monomial,show (j:ℕ)≠(i:ℕ) from fun h => hj (Fin.ext h)]
    · simp
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have he (i : Fin (k+1)) : ⟪w i,x⟫_ℂ=0 := by rw [←hCoeff,hx,Polynomial.coeff_zero]
    have H := congrArg ((innerSL ℂ x).toLinearMap) (w.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at H
    have h0 (i : Fin (k+1)) : ⟪x,w i⟫_ℂ=0 := by rw [←inner_conj_symm,he,map_zero]
    change (∑ i, w.repr x i*⟪x,w i⟫_ℂ)=⟪x,x⟫_ℂ at H
    simp [h0] at H
    exact (inner_self_eq_zero.mp H.symm)
  have hDeg (x : E) : (f x).natDegree≤k := by
    change (∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (⟪w j,x⟫_ℂ)).natDegree≤k
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun j _ => (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.2))
  have hEval (t : ℂ) (x : E) : (f x).eval t=⟪normalCurve (fun i => w i) (star t),x⟫_ℂ := by
    change (∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (⟪w j,x⟫_ℂ)).eval t=_
    simp only [normalCurve,Polynomial.eval_finset_sum,Polynomial.eval_monomial,sum_inner,inner_smul_left,
      starRingEnd_apply,star_pow,star_star]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm (⟪w i,x⟫_ℂ) (t^(i:ℕ))
  refine ⟨f,hinj,hDeg,fun x => ?_,hEval⟩
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_X,neg_mul]
  apply eq_neg_of_add_eq_zero_left
  have H := (Submodule.mem_orthogonal' _ _).mp (hCurve t) ((U+t • V) x) ⟨x,rfl⟩
  rw [LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    ←hEval,←hEval] at H
  exact H
#print axioms actual_normal_curve_supplies_pencil_recursion
end PPTRank

