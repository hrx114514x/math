import Suite.FranklV10MaskedKLDefect
import Suite.FranklV22ShiftLateScalar
import Mathlib.Analysis.Convex.Deriv

namespace FranklV22ThreeCopyBinaryPinsker
open Set Real FranklV10MaskedKLDefect FranklV10MaskedConstants
open FranklV10MaskedCurvature

/-- Exact binary Pinsker inequality in nats, including endpoint test
probabilities. Reference probability lies strictly between 0 and 1. -/
theorem binary_pinsker {s u : ℝ} (hs : 0<s) (hs1 : s<1) (hu : 0≤u) (hu1 : u≤1) :
    2*(u-s)^2≤bernKL s u := by
  let F := fun x => bernKL s x-2*(x-s)^2
  let F' := fun x => bernKL' s x-4*(x-s)
  let F'' := fun x : ℝ => 1/(x*(1-x))-4
  have hDer {x : ℝ} (hx : 0<x) (hx1 : x<1) : HasDerivAt F (F' x) x := by
    have h := (bernKL_derivative (s:=s) hx hx1).sub (((hasDerivAt_id x).sub_const s).pow 2 |>.const_mul 2)
    convert h using 1
    unfold F'
    norm_num
    ring
  have hcont : Continuous F := by
    unfold F bernKL bitEntropy FranklV10Coupling.entropyTerm
    have h1 := continuous_negMulLog
    have h2 := continuous_negMulLog.comp (show Continuous (fun x : ℝ => 1-x) by fun_prop)
    unfold negMulLog at h1 h2
    fun_prop
  have hc : ConvexOn ℝ (Icc 0 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=F') (f'':=F'') (convex_Icc 0 1) hcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hDer hx.1 hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h := (bernKL_prime_derivative (s:=s) hx.1 hx.2).sub
        (((hasDerivAt_id x).sub_const s).const_mul 4)
      simpa only [F',F'',mul_one] using h.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hprod : 0<x*(1-x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hh : 4≤1/(x*(1-x)) := (le_div_iff₀ hprod).mpr (by nlinarith [sq_nonneg (x-1/2)])
      exact sub_nonneg.mpr hh
  have hFs : F s=0 := by
    unfold F bernKL bitEntropy FranklV10Coupling.entropyTerm
    ring
  have hF's : F' s=0 := by
    unfold F' bernKL' entropySlope
    ring
  have hAt := hDer hs hs1
  rw [hF's] at hAt
  have hmS : s∈Icc (0:ℝ) 1 := ⟨hs.le,hs1.le⟩
  have hmU : u∈Icc (0:ℝ) 1 := ⟨hu,hu1⟩
  apply sub_nonneg.mp
  change 0≤F u
  rcases lt_trichotomy s u with hsu|rfl|hus
  · have hh := hc.le_slope_of_hasDerivAt hmS hmU hsu hAt
    rw [slope_def_field,hFs,sub_zero] at hh
    simpa using (le_div_iff₀ (sub_pos.mpr hsu)).mp hh
  · rw [hFs]
  · have hh := hc.slope_le_of_hasDerivAt hmU hmS hus hAt
    rw [slope_def_field,hFs,zero_sub,neg_div] at hh
    simpa using (le_div_iff₀ (sub_pos.mpr hus)).mp (neg_nonpos.mp hh)

end FranklV22ThreeCopyBinaryPinsker
#print axioms FranklV22ThreeCopyBinaryPinsker.binary_pinsker
