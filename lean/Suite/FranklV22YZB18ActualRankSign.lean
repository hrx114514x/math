import Suite.FranklV22YZLateRankAllActual
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklV22YZB18ActualRankSign
open Real Set
open FranklV22YZEarlyRawTransfer (sourceS sourceθ)
open FranklV22YZLateRankConjugate (adjustedRank adjustedRank_deriv slope_deriv curv k)
open FranklV22YZLateRankMeanMonotone (normRank literal_rank_not_smaller_than_reference)

theorem original_B37_rank_nonnegative {m ζ : ℝ}
    (M : sourceS≤m) (M1 : m<1)
    (Z0 : 0≤ζ) (Z1 : ζ≤m*(1-m)) :
    0≤normRank sourceθ sourceS ζ m := by
  let s : ℝ := 0.6112
  let θ := FranklV22YZLateRankAllActual.θ
  have sE : sourceS=s := by norm_num [sourceS,s]
  have thE : sourceθ=θ := by
    change ((1/2-sourceS*sourceS)/(sourceS-sourceS*sourceS)-0.014)=((1/2-s*s)/(s-s*s)-0.014)
    rw [sE]
  rw [sE] at M ⊢
  rw [thE]
  let r := 1-θ
  let cap := s*(1-s)
  have S : s∈Ioo (0:ℝ) 1 := by norm_num [s]
  have Th : θ∈Ioo (0:ℝ) 1 := by rw [←thE]; norm_num [sourceθ,sourceS]
  have R : 0<r := sub_pos.mpr Th.2
  have S1 : (1/2:ℝ)≤s := by norm_num [s,sourceS]
  have Cap : ζ≤cap := by
    apply Z1.trans
    unfold cap
    have HS : (1:ℝ)≤m+s := calc
      1=(1/2:ℝ)+(1/2:ℝ) := by norm_num
      _ ≤ s+s := add_le_add S1 S1
      _ ≤ m+s := add_le_add_right M s
    nlinarith only [mul_nonneg (sub_nonneg.mpr M) (sub_nonneg.mpr HS)]
  have curv0 (v : ℝ) (V : v∈Icc (0:ℝ) cap) : 0≤curv v := by
    let y := s*s+v
    let z := θ*s+r*y
    have Y0 : 0<y := by
      unfold y
      exact (mul_pos S.1 S.1).trans_le (le_add_of_nonneg_right V.1)
    have YS : y≤s := by unfold y; have H := V.2; unfold cap at H; nlinarith only [H]
    have Y1 : y<1 := YS.trans_lt S.2
    have Z0 : 0<z := add_pos (mul_pos Th.1 S.1) (mul_pos R Y0)
    have ZS : z≤s := by
      have H := mul_le_mul_of_nonneg_left YS R.le
      unfold z r at H ⊢
      linarith only [H]
    have Z1 : z<1 := ZS.trans_lt S.2
    have H : r*(y*(1-y)) ≤ z*(1-z) := by
      have A := mul_nonneg (mul_nonneg Th.1.le S.1.le) (sub_nonneg.mpr S.2.le)
      have B := mul_nonneg (mul_nonneg Th.1.le R.le) (sq_nonneg (s-y))
      unfold z r at *
      nlinarith only [A,B]
    change 0≤1/(y*(1-y))-r/(z*(1-z))
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (mul_pos Z0 (sub_pos.mpr Z1)) (mul_pos Y0 (sub_pos.mpr Y1))).mpr
    simpa only [one_mul] using H
  have MS : MonotoneOn FranklV22YZLateRankConjugate.slope (Icc (0:ℝ) cap) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun v V=>(slope_deriv V).continuousAt.continuousWithinAt
    · exact fun v V=>(slope_deriv (interior_subset V)).differentiableAt.differentiableWithinAt
    · intro v V
      rw [(slope_deriv (interior_subset V)).deriv]
      exact curv0 v (interior_subset V)
  have SZ : FranklV22YZLateRankConjugate.slope 0=0 := by unfold FranklV22YZLateRankConjugate.slope k; ring
  have cap0 : 0≤cap := mul_nonneg S.1.le (sub_nonneg.mpr S.2.le)
  have MR : MonotoneOn adjustedRank (Icc (0:ℝ) cap) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun v V=>(adjustedRank_deriv V).continuousAt.continuousWithinAt
    · exact fun v V=>(adjustedRank_deriv (interior_subset V)).differentiableAt.differentiableWithinAt
    · intro v V
      have V' := interior_subset V
      rw [(adjustedRank_deriv V').deriv,←SZ]
      exact MS ⟨le_rfl,cap0⟩ V' V'.1
  have SZ' : adjustedRank 0=0 := by simp [adjustedRank]
  have G : 0≤adjustedRank ζ := by rw [←SZ']; exact MR ⟨le_rfl,cap0⟩ ⟨Z0,Cap⟩ Z0
  have Norm : normRank θ s ζ s=adjustedRank ζ :=
    FranklV22YZLateRankAllActual.normative_reference_rank ζ
  rw [←Norm] at G
  exact G.trans (literal_rank_not_smaller_than_reference Th S1 M M1 Z0 Z1)

end FranklV22YZB18ActualRankSign
#print axioms FranklV22YZB18ActualRankSign.original_B37_rank_nonnegative
