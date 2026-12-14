import Suite.FranklV22YZAffineUpperSquare
namespace FranklV22YZAffineBBWitness
open Real Set FranklV22ShiftRatEntropy FranklV22ShiftEntropyConcave
open FranklV22YZEndpointCompact FranklV22YZExteriorGram FranklV22YZBreakpoints
private theorem rb (x l r : ℚ) (hv : valid x) (hl : l≤Hlo x) (hr : Hhi x≤r) :
    (l:ℝ)≤h (x:ℝ) ∧ h (x:ℝ)≤(r:ℝ) :=
  ⟨(Rat.cast_le.mpr hl).trans (bounded_h x hv).1,(bounded_h x hv).2.trans (Rat.cast_le.mpr hr)⟩
theorem literal_BB_bound_is_insufficient :
    let x : ℝ := 0.63
    let y : ℝ := 0.31
    0.1898*g x*g y+0.1259*max 0 (V x y-switchCost (x*y))+0.012 < D x y := by
  dsimp
  have A := rb 0.63 0.6589 0.6590 (by native_decide) (by native_decide) (by native_decide)
  have B := rb 0.31 0.6190 0.6192 (by native_decide) (by native_decide) (by native_decide)
  have C := rb 0.1953 0.4938 0.4939 (by native_decide) (by native_decide) (by native_decide)
  have G := rb 0.3969 0.67 (0.82^2) (by native_decide) (by native_decide) (by native_decide)
  have K := rb 0.0961 0.31 (0.563^2) (by native_decide) (by native_decide) (by native_decide)
  have hg : g (0.63:ℝ)≤0.82 := by
    unfold g
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    norm_num at G ⊢
    exact G.2
  have hk : g (0.31:ℝ)≤0.563 := by
    unfold g
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    norm_num at K ⊢
    exact K.2
  let p : ℚ := (0.1953)^2+3*(1-0.1953)^2
  have S := (FranklV22ShiftRatLog.directed_log p (by native_decide) (by native_decide)).1
  have R : (0.683:ℝ)≤(FranklV22ShiftRatLog.lower p : ℝ) := by
    exact (Rat.cast_le.mpr (show (0.683:ℚ)≤FranklV22ShiftRatLog.lower p by native_decide))
  have sc : (0.683:ℝ)≤switchCost ((0.63:ℝ)*0.31) := by
    unfold switchCost
    rw [if_pos (by norm_num : (0.63:ℝ)*0.31<1/2)]
    have T := R.trans S
    norm_num [p] at T ⊢
    exact T
  norm_num at A B C
  have bb : max 0 (V (0.63:ℝ) 0.31-switchCost (0.63*0.31))≤0.001 := by
    apply max_le (by norm_num)
    unfold V
    linarith only [A.2,B.2,sc]
  have H := mul_le_mul hg hk (show 0≤g (0.31:ℝ) from sqrt_nonneg _) (by norm_num : (0:ℝ)≤0.82)
  unfold D
  have E : h ((0.63:ℝ)*0.31) ≤ 0.4939 := by norm_num at C ⊢; exact C.2
  linarith only [A.1,B.1,bb,H,E]
#print axioms literal_BB_bound_is_insufficient
end FranklV22YZAffineBBWitness
