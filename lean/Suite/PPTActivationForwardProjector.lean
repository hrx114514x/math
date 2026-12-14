import Suite.PPTActivationForwardContraction
import Suite.PPTActivationEffects
import Suite.PPTV24QuantDefectWitness
import Suite.PPTV24QuantSourceLHermitian
namespace PPTActivationForward
open LeanSuite.PPTSlot (pairOuter quadSize quadSize_nonneg)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

def aliceForbidden (a : A→ℂ) : Matrix A A ℂ := 1 - pairOuter a a

theorem alice_unit_dot (a : A→ℂ) (an : quadSize a=1) :
    star a ⬝ᵥ a=1 := by
  have h := LeanSuite.PPTSlot.form_one_real a
  change (star a ⬝ᵥ ((1 : Matrix A A ℂ)*ᵥa))=(quadSize a:ℂ) at h
  rw [Matrix.one_mulVec,an,Complex.ofReal_one] at h
  exact h

theorem alice_outer_algebra (a : A→ℂ) (an : quadSize a=1) :
    (pairOuter a a).IsHermitian ∧ pairOuter a a*pairOuter a a=pairOuter a a := by
  constructor
  · exact LeanSuite.PPTSlot.quant_source_pairOuter_conjTranspose a a
  · ext i j
    simp only [pairOuter,Matrix.mul_apply]
    have h := alice_unit_dot a an
    change (∑ r,star (a r)*a r)=1 at h
    calc
      _=(a i*star (a j))*(∑ r,star (a r)*a r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun r _=>by ring)
      _=_ := by rw [h,mul_one]

theorem alice_forbidden_orthogonal (a : A→ℂ) (an : quadSize a=1) :
    PPTActivationEffects.OrthogonalProjection (aliceForbidden a) := by
  obtain ⟨h,id⟩:=alice_outer_algebra a an
  constructor
  · exact Matrix.isHermitian_one.sub h
  · simp only [aliceForbidden,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,id,sub_sub_cancel,sub_self,sub_zero]

theorem alice_forbidden_fixed_iff (a x : A→ℂ) (an : quadSize a=1) :
    aliceForbidden a*ᵥx=x ↔ star a ⬝ᵥ x=0 := by
  have za : a≠0 := by
    intro e
    have h := alice_unit_dot a an
    simp [e] at h
  have z (j : A) : (pairOuter a a*ᵥx) j=a j*(star a ⬝ᵥ x) := by
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,pairOuter,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [aliceForbidden,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_self]
  constructor
  · intro h
    by_contra hz
    apply za
    funext j
    have e := congrFun h j
    rw [z,Pi.zero_apply] at e
    rcases mul_eq_zero.mp e with ha|ha
    · exact ha
    · exact (hz ha).elim
  · intro h
    funext j
    simp [z,h]

#print axioms alice_forbidden_orthogonal
#print axioms alice_forbidden_fixed_iff
end
end PPTActivationForward
