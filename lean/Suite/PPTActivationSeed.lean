import Suite.PPTPencilEntangled
import Suite.PPTActivationSteering
import Suite.PPTActivationEffects

open scoped BigOperators Matrix ComplexOrder
namespace PPTActivationSeed
open PPTPencilKernel PPTPencilRoots PPTPencilSpan PPTPencilData PPTStateCertificate
open PPTPencilEntangled

theorem actual_seed_positive : statePaired.PosSemidef := state_ppt.1.submatrix bp

private theorem tensor_membership (x : ℝ) (hx : eval x p = 0) :
    statePaired.mulVec (PPTProductKernel.tensor
      (fun i : A => ((eval x (leftPoly i) : ℝ) : ℂ))
      (fun j : B => ((eval x (rightPoly j) : ℝ) : ℂ))) = 0 := by
  have hmap (w : IP) : eval (x:ℂ) w = (↑(eval x w : ℝ) : ℂ) :=
    (eval_map Complex.ofRealHom x w).symm
  have hx' : eval (x:ℂ) p = 0 := by rw [hmap, hx, Complex.ofReal_zero]
  funext i
  have h := congrFun (kills_root_direction (x:ℂ) hx') (bp i)
  change (∑ k : I, stateC (bp i) k * eval (x:ℂ) (direction k)) = 0 at h
  rw [← Equiv.sum_comp bp] at h
  change (∑ j : A × B, stateC (bp i) (bp j) *
    (((eval x (leftPoly j.1) : ℝ):ℂ)*((eval x (rightPoly j.2) : ℝ):ℂ))) = 0
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  have hfac := direction_factor (x:ℂ) j.1 j.2
  rw [hfac, hmap, hmap]

/-- The supplied 6×10 seed really has a finite unextendible list in its
kernel, in the stronger pairing form needed by activation, not just an
existential proof of entanglement. -/
theorem actual_seed_kernel_tests :
    ∃ (left : K → A → ℂ) (right : K → B → ℂ),
      (∀ i, statePaired.mulVec (PPTProductKernel.tensor (left i) (right i)) = 0) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → ∃ i,
        dotProduct (star (left i)) x ≠ 0 ∧ dotProduct (star (right i)) y ≠ 0) := by
  obtain ⟨roots,_,hr⟩ := fifteen_roots
  let L := rootVector leftPoly roots
  let R := rootVector rightPoly roots
  refine ⟨L,R,fun i => tensor_membership (roots i) (hr i).2,fun x y hx hy => ?_⟩
  classical
  by_contra hn
  have hz (i : K) : dotProduct (star (L i)) x * dotProduct (star (R i)) y = 0 := by
    by_cases h : dotProduct (star (L i)) x = 0
    · rw [h,zero_mul]
    · have h' : dotProduct (star (R i)) y = 0 := by
        by_contra hh
        exact hn ⟨i,h,hh⟩
      rw [h',mul_zero]
  have hL := actual_left_span roots (fun i => (hr i).1) x
  have hR := actual_right_span roots (fun i => (hr i).1) y
  rcases PPTCover.two_sides (L:=6) (R:=10) (by decide)
    (fun i a => dotProduct (star (L i)) a) (fun i b => dotProduct (star (R i)) b)
    x y hL hR hz with hh | hh
  · exact hx hh
  · exact hy hh

theorem seedPaired_trace : statePaired.trace = (26351799309769088016 : ℂ) := by
  change (∑ i : A × B, cq (stateQ (bp i) (bp i))) = _
  rw [Equiv.sum_comp bp (fun i : I => cq (stateQ i i)), ← map_sum]
  change cq stateQ.trace = _
  rw [exact_trace]
  norm_num [cq]

noncomputable def normalizedSeed : Matrix (A × B) (A × B) ℂ :=
  (26351799309769088016:ℂ)⁻¹ • statePaired

/-- The actual supplied 6×10 state normalized to unit trace, together with
the exact activation hypothesis on a finite product-kernel family. -/
theorem normalized_seed_kernel_tests :
    normalizedSeed.PosSemidef ∧ normalizedSeed.trace = 1 ∧
    ∃ (left : K → A → ℂ) (right : K → B → ℂ),
      (∀ i, normalizedSeed.mulVec (PPTProductKernel.tensor (left i) (right i)) = 0) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → ∃ i,
        dotProduct (star (left i)) x ≠ 0 ∧ dotProduct (star (right i)) y ≠ 0) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedSeed,Complex.ofReal_inv,Complex.ofReal_ofNat] using
      PPTActivationEffects.nonneg_smul actual_seed_positive
        (show 0 ≤ (26351799309769088016:ℝ)⁻¹ by positivity)
  · rw [normalizedSeed,Matrix.trace_smul,seedPaired_trace,smul_eq_mul]
    exact inv_mul_cancel₀ (by norm_num)
  · obtain ⟨L,R,hkill,hunext⟩ := actual_seed_kernel_tests
    refine ⟨L,R,fun i => ?_,hunext⟩
    rw [normalizedSeed, Matrix.smul_mulVec_assoc,hkill i,smul_zero]

#print axioms normalized_seed_kernel_tests
#print axioms actual_seed_kernel_tests
end PPTActivationSeed
