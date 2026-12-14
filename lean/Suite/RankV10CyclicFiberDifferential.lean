import Suite.RankV10CyclicFiberDescend
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace PPTRank
open Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem cyclic_fiber_analytic_path_slope (p h : V) :
    HasDerivAt (fun t : ℂ=>p+t•h) h 0 := by
  simpa using ((hasDerivAt_id (0:ℂ)).smul_const h).const_add p

/-- First derivative in the source at the actual affine path through
the regular pivot. The coefficient function is a continuous dual
vector, so the differentiation uses its true product rule. -/
theorem cyclic_fiber_actual_first_differential
    (Ψ : V→L[ℂ] V→L[ℂ] E) (Q : V→L[ℂ]V→L[ℂ]ℂ)
    (p h v : V) (w : ℂ→E→L[ℂ]ℂ) (w' : E→L[ℂ]ℂ)
    (Hw : HasDerivAt w w' 0)
    (H : (fun t : ℂ=>Q (p+t•h) v) =ᶠ[𝓝 0] fun t=>w t (Ψ (p+t•h) v)) :
    Q h v-w 0 (Ψ h v)=w' (Ψ p v) := by
  have line := cyclic_fiber_analytic_path_slope p h
  have Dq : HasDerivAt (fun t : ℂ=>Q (p+t•h) v) (Q h v) 0 :=
    (Q.flip v).hasFDerivAt.comp_hasDerivAt 0 line
  have Dp : HasDerivAt (fun t : ℂ=>Ψ (p+t•h) v) (Ψ h v) 0 :=
    (Ψ.flip v).hasFDerivAt.comp_hasDerivAt 0 line
  have Dw := Hw.clm_apply Dp
  have E := Dq.unique (Dw.congr_of_eventuallyEq H)
  simp only [zero_smul,add_zero] at E
  exact sub_eq_iff_eq_add.mpr E

/-- Second differential: a genuine differentiable kernel section is
allowed to move. No replacement of the derivative of the moving
section by zero is made. -/
theorem cyclic_fiber_actual_second_differential
    (Ψ : V→L[ℂ]V→L[ℂ]E) (Q : V→L[ℂ]V→L[ℂ]ℂ)
    (v s' : V) (s : ℂ→V) (Hs : HasDerivAt s s' 0)
    (w : ℂ→E→L[ℂ]ℂ) (w' : E→L[ℂ]ℂ) (Hw : HasDerivAt w w' 0)
    (H : (fun t : ℂ=>Q (s t) v) =ᶠ[𝓝 0] fun t=>w t (Ψ (s t) v)) :
    Q s' v-w 0 (Ψ s' v)=w' (Ψ (s 0) v) := by
  have Dq : HasDerivAt (fun t : ℂ=>Q (s t) v) (Q s' v) 0 :=
    (Q.flip v).hasFDerivAt.comp_hasDerivAt 0 Hs
  have Dp : HasDerivAt (fun t : ℂ=>Ψ (s t) v) (Ψ s' v) 0 :=
    (Ψ.flip v).hasFDerivAt.comp_hasDerivAt 0 Hs
  have Dw := Hw.clm_apply Dp
  exact sub_eq_iff_eq_add.mpr (Dq.unique (Dw.congr_of_eventuallyEq H))

#print axioms cyclic_fiber_actual_first_differential
#print axioms cyclic_fiber_actual_second_differential
end
end PPTRank
