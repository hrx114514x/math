import Suite.RankV10ActualOldZeroAffineChart
import Mathlib.Algebra.Star.Module

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2400000

/-- An antilinear involution transfers the old normalized affine chart
to another literal affine chart, with pointwise conjugate coordinates. -/
theorem conjugate_affine_chart_transfer
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (cc : A → A) (cadd : ∀ a b, cc (a+b)=cc a+cc b)
    (cs : ∀ (r : ℂ) a, cc (r • a)=star r • cc a)
    (ci : Function.Involutive cc)
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (hL : L a₀=1)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) :
    ∃ (M : A →ₗ[ℂ] ℂ) (e : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker M),
      (∀ a, M a = star (L (cc a))) ∧ M (cc a₀)=1 ∧
      ∀ x : Fin 2 → ℂ, cc a₀+(e (fun i => star (x i)) : A) = cc (a₀+(d x : A)) := by
  classical
  let M : A →ₗ[ℂ] ℂ := {
    toFun := fun a => star (L (cc a))
    map_add' := by intro a b; simp [cadd,map_add,star_add]
    map_smul' := by intro r a; simp [cs,map_smul,star_mul,smul_eq_mul,mul_comm]
  }
  let cj (x : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => star (x i)
  have hcj : Function.Involutive cj := by intro x; funext i; simp [cj]
  let f : (Fin 2 → ℂ) →ₗ[ℂ] LinearMap.ker M := {
    toFun := fun x => ⟨cc (d (cj x)),by
      change star (L (cc (cc (d (cj x) : A)))) = 0
      rw [ci,show L (d (cj x) : A) = 0 from (d (cj x)).2,star_zero]⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      change cc (d (cj (a+b)) : A) = cc (d (cj a) : A) + cc (d (cj b) : A)
      rw [show cj (a+b) = cj a+cj b by funext i; simp [cj,star_add],map_add,Submodule.coe_add,cadd]
    map_smul' := by
      intro r a
      apply Subtype.ext
      change cc (d (cj (r • a)) : A) = r • cc (d (cj a) : A)
      rw [show cj (r • a) = star r • cj a by funext i; simp [cj,star_mul,smul_eq_mul,mul_comm],
        map_smul,Submodule.coe_smul,cs,star_star]
  }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply hcj.injective
      apply d.injective
      apply Subtype.ext
      apply ci.injective
      exact congrArg (fun v : LinearMap.ker M => (v:A)) h
    · intro a
      have hL0 : L (cc (a:A)) = 0 := by
        have he : star (L (cc (a:A))) = 0 := a.2
        simpa only [star_star,star_zero] using congrArg star he
      let v : LinearMap.ker L := ⟨_,hL0⟩
      refine ⟨cj (d.symm v),Subtype.ext ?_⟩
      change cc (d (cj (cj (d.symm v))) : A) = (a:A)
      rw [hcj,LinearEquiv.apply_symm_apply]
      exact ci _
  let e := LinearEquiv.ofBijective f hf
  refine ⟨M,e,fun _ => rfl,?_,?_⟩
  · change star (L (cc (cc a₀))) = 1
    rw [ci,hL,star_one]
  · intro x
    change cc a₀+cc (d (cj (cj x)) : A) = _
    rw [hcj,cadd]

#print axioms conjugate_affine_chart_transfer
end PPTRank
