import Suite.PPTV24GrowingSeedLinearization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1800000

theorem quantitative_complex_local_inverse_injective
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (f : E→E) (a : E) (D : E→L[ℂ]E)
    (df : HasStrictFDerivAt f D a) (di : Function.Injective D) :
    ∃ g : E→E, ContinuousAt g (f a) ∧ g (f a)=a ∧
      ∀ᶠ y in 𝓝 (f a), f (g y)=y := by
  have inj : Function.Injective (D : E→ₗ[ℂ]E) := di
  have surj : Function.Surjective (D : E→ₗ[ℂ]E) := LinearMap.injective_iff_surjective.mp inj
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have he : (e : E→L[ℂ]E)=D := by
    ext x
    rfl
  have h : HasStrictFDerivAt f (e : E→L[ℂ]E) a := he ▸ df
  exact ⟨h.localInverse f e a,h.localInverse_continuousAt,h.localInverse_apply_image,h.eventually_right_inverse⟩

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

def seedCollisionPivotMap (d s : B→ℂ) (off : B→B→ℂ) (i : B) (c : ℂ) (p : E) : E :=
  (p.2.2.1,p.2.2.2 i-c,∑ j,(p.2.2.1-s j)*p.2.2.2 j,
    fun k=>(p.2.1+p.2.2.1*d k+(d k)^2)*p.2.2.2 k+p.1*(∑ j,off k j*p.2.2.2 j))

theorem seedCollisionPivotMap_strict_derivative (d s : B→ℂ) (off : B→B→ℂ)
    (i : B) (c z t : ℂ) (y : B→ℂ) :
    ∃ D : E→L[ℂ]E, HasStrictFDerivAt (seedCollisionPivotMap d s off i c) D (0,z,t,y) ∧
      ∀ q : E, D q=
        (q.2.2.1,q.2.2.2 i,
          (∑ j,(t-s j)*q.2.2.2 j)+q.2.2.1*(∑ j,y j),
          fun k=>(z+t*d k+(d k)^2)*q.2.2.2 k+(q.2.1+q.2.2.1*d k)*y k+
            q.1*(∑ j,off k j*y j)) := by
  let p : E := (0,z,t,y)
  let h : E→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ _
  let zL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let tL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _))
  let yL (j : B) : E→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))
  have bottom (j : B) := ((tL.hasStrictFDerivAt (x:=p)).sub_const (s j)).mul (yL j).hasStrictFDerivAt
  have bot := HasStrictFDerivAt.sum (u:=Finset.univ) (fun j _=>bottom j)
  have top (k : B) := (((zL.hasStrictFDerivAt (x:=p)).add
      ((tL.hasStrictFDerivAt (x:=p)).mul_const (d k))).add_const ((d k)^2)).mul
        (yL k).hasStrictFDerivAt
  have offL (k : B) := HasStrictFDerivAt.sum (u:=Finset.univ)
      (fun j _=>((yL j).hasStrictFDerivAt (x:=p)).const_mul (off k j))
  have topL (k : B) := (top k).add ((h.hasStrictFDerivAt (x:=p)).mul (offL k))
  have all := (tL.hasStrictFDerivAt (x:=p)).prodMk
    (((yL i).hasStrictFDerivAt (x:=p)).sub_const c |>.prodMk
      (bot.prodMk (hasStrictFDerivAt_pi.mpr topL)))
  refine ⟨_,all,?_⟩
  intro q
  simp [h,zL,tL,yL,p,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_comm,add_comm,add_left_comm]
  funext k
  ring

#print axioms quantitative_complex_local_inverse_injective
#print axioms seedCollisionPivotMap_strict_derivative
end
end LeanSuite.PPTSlot
