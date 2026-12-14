import Suite.FranklV10MaskedCurvature
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

namespace FranklV10MaskedGlue
open Set Filter Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCurvature
open scoped Topology
noncomputable section

def glue (b : ℝ) (l r : ℝ → ℝ) (u : ℝ) := if u≤b then l u else r u

theorem glue_deriv {b d : ℝ} {l r : ℝ → ℝ} (he : l b=r b)
    (hl : HasDerivAt l d b) (hr : HasDerivAt r d b) :
    HasDerivAt (glue b l r) d b := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hsets : ({(0:ℝ)} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by
    ext x
    simp only [mem_compl_iff,mem_singleton_iff,mem_union,mem_Iio,mem_Ioi,ne_iff_lt_or_gt]
  rw [hsets,nhdsWithin_union]
  apply Filter.tendsto_sup.mpr
  constructor
  · apply hl.tendsto_slope_zero_left.congr'
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[<] (0:ℝ), x∈Iio (0:ℝ))] with x hx
    simp [glue, show b+x≤b by linarith [mem_Iio.mp hx]]
  · apply hr.tendsto_slope_zero_right.congr'
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x∈Ioi (0:ℝ))] with x hx
    simp [glue,show ¬b+x≤b by linarith [mem_Ioi.mp hx],he]

def maskL (x c u : ℝ) := bitEntropy (x*u)-c*x*bitEntropy u
def maskR (x c b u : ℝ) := bitEntropy (x*u)-c*x*(-u*log b-(1-u)*log (1-b))

theorem left_deriv {x c u : ℝ} (hx : 0<x) (hx' : x≤1) (hu : 0<u) (hu' : u<1) :
    HasDerivAt (maskL x c) (slopeL x c u) u := by
  have hxup := mul_pos hx hu
  have hxu' : x*u<1 := (mul_le_of_le_one_left hu.le hx').trans_lt hu'
  have ht : HasDerivAt (fun t : ℝ => x*t) x u := by simpa using (hasDerivAt_id u).const_mul x
  convert ((bitEntropy_deriv hxup hxu').comp u ht).sub ((bitEntropy_deriv hu hu').const_mul (c*x)) using 1
  unfold slopeL
  ring

theorem right_deriv {x c b u : ℝ} (hx : 0<x) (hx' : x≤1) (hu : 0<u) (hu' : u<1) :
    HasDerivAt (maskR x c b) (slopeR x c b u) u := by
  have hxup := mul_pos hx hu
  have hxu' : x*u<1 := (mul_le_of_le_one_left hu.le hx').trans_lt hu'
  have ht : HasDerivAt (fun t : ℝ => x*t) x u := by simpa using (hasDerivAt_id u).const_mul x
  have hlin := (((hasDerivAt_id u).neg.mul_const (log b)).sub
    (((hasDerivAt_id u).const_sub 1).mul_const (log (1-b)))).const_mul (c*x)
  convert ((bitEntropy_deriv hxup hxu').comp u ht).sub hlin using 1
  unfold slopeR entropySlope
  ring

theorem mask_glue_deriv {x c b u : ℝ} (hx : 0<x) (hx' : x≤1) (hu : 0<u) (hu' : u<1) :
    HasDerivAt (glue b (maskL x c) (maskR x c b))
      (if u≤b then slopeL x c u else slopeR x c b u) u := by
  rcases lt_trichotomy u b with hab|rfl|hab
  · simp only [if_pos hab.le]
    apply (left_deriv hx hx' hu hu').congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hab] with y hy
    simp [glue,(mem_Iio.mp hy).le]
  · simp only [if_pos le_rfl]
    apply glue_deriv
    · unfold maskL maskR bitEntropy entropyTerm
      ring
    · exact left_deriv hx hx' hu hu'
    · exact right_deriv hx hx' hu hu'
  · simp only [if_neg (not_le.mpr hab)]
    apply (right_deriv hx hx' hu hu').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hab] with y hy
    simp [glue,not_le.mpr (mem_Ioi.mp hy)]

end
end FranklV10MaskedGlue
#print axioms FranklV10MaskedGlue.mask_glue_deriv
