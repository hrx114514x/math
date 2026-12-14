import Suite.FranklV22YZLateTwoRootPrice
import Suite.FranklV22YZLateTwoRootRaw

namespace FranklV22YZLateOuterTailRoot
open Real Set
open FranklV22YZLateTwoRootPrice (price twoBranch)
open FranklV22YZLateTwoRootRaw (Bk)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope bitEntropy_deriv)

private theorem Bk_zero (k : ℝ) : Bk k 0=0 := by simp [Bk,bitEntropy_eq_bin]

theorem small_Bk_is_monotone {k d : ℝ} (d0 : 0<d) (d1 : d<1)
    (slope : k≤entropySlope (d*d)) : MonotoneOn (Bk k) (Set.Icc 0 (d*d)) := by
  have dd : d*d<1 := (mul_lt_of_lt_one_right d0 d1).trans d1
  have E {p : ℝ} (P : p∈Ioo (0:ℝ) 1) : HasDerivAt (Bk k) (entropySlope p-k) p := by
    unfold Bk
    convert (bitEntropy_deriv P.1 P.2).sub ((hasDerivAt_id p).const_mul k) using 1 <;> ring
  have C : Continuous (Bk k) := by
    change Continuous (fun p=>bitEntropy p-k*p)
    simp only [bitEntropy_eq_bin]
    exact binEntropy_continuous.sub (continuous_const.mul continuous_id)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C.continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    exact (E ⟨hp.1,hp.2.trans dd⟩).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(E ⟨hp.1,hp.2.trans dd⟩).deriv]
    apply sub_nonneg.mpr
    apply slope.trans
    unfold entropySlope
    have A : 0<1-d*d := sub_pos.mpr dd
    have B : 0<1-p := sub_pos.mpr (hp.2.trans dd)
    have Ln := log_le_log A (sub_le_sub_left hp.2.le _)
    have Ln' := log_le_log hp.1 hp.2.le
    linarith only [Ln,Ln']

theorem original_D2_tail_constrained {m k τ δ b d x : ℝ}
    (M : 0<m) (T : 0<τ) (Δ : 0≤δ) (B : 0≤b)
    (X : 0<x) (xd : x≤d) (d1 : d<1)
    (slope : k≤entropySlope (d*d))
    (guard : Bk k (d*d)<m^2*τ^2-δ*b) :
    m*(τ^2-δ*b/m^2)/x≤twoBranch (x/m) (A0 (x*x)-k) τ b δ m := by
  let f := τ^2-δ*b/m^2
  let D := A0 (x*x)-k
  have d0 := X.trans_le xd
  have H := small_Bk_is_monotone d0 d1 slope
  have X2 : x*x≤d*d := mul_le_mul xd xd X.le d0.le
  have Q : 0≤Bk k (x*x) := by
    have F := H (show (0:ℝ)∈Icc 0 (d*d) from ⟨le_rfl,mul_nonneg d0.le d0.le⟩)
      (show x*x∈Icc 0 (d*d) from ⟨mul_nonneg X.le X.le,X2⟩) (mul_nonneg X.le X.le)
    rwa [Bk_zero] at F
  have R := H (show x*x∈Icc 0 (d*d) from ⟨mul_nonneg X.le X.le,X2⟩)
    (show d*d∈Icc 0 (d*d) from ⟨mul_nonneg d0.le d0.le,le_rfl⟩) X2
  have E : Bk k (x*x)=x^2*D := by unfold Bk D A0; field_simp [X.ne']; ring
  rw [E] at Q R
  have D0 : 0≤D := nonneg_of_mul_nonneg_right Q (pow_pos X _)
  have G : x^2*D<m^2*f := by
    have J := R.trans_lt guard
    have F : m^2*f=m^2*τ^2-δ*b := by unfold f; field_simp [M.ne']; ring
    exact F ▸ J
  have f0 : 0<f := by
    by_contra! Fneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) Fneg)) (Q.trans_lt G)
  have fee_sqrt_lt : x/m*sqrt D<sqrt f := by
    have K : x*sqrt D<m*sqrt f := by
      by_contra! Kbad
      have Z := pow_le_pow_left₀ (mul_nonneg M.le (sqrt_nonneg f)) Kbad 2
      rw [mul_pow,mul_pow,sq_sqrt D0,sq_sqrt f0.le] at Z
      exact (not_lt_of_ge Z) G
    have G : x/m*sqrt D=(x*sqrt D)/m := by ring
    rw [G]
    exact (div_lt_iff₀ M).2 (by simpa only [mul_comm m] using K)
  have F : sqrt f≤τ := by
    have F0 : f≤τ^2 := by unfold f; exact sub_le_self _ (div_nonneg (mul_nonneg Δ B) (sq_nonneg m))
    exact (sqrt_le_sqrt F0).trans_eq (sqrt_sq T.le)
  have Y1 : ¬(0<D ∧ τ≤x/m*sqrt D) := fun J=>not_lt_of_ge J.2 (fee_sqrt_lt.trans_le F)
  have Y2 : ¬(0<D ∧ sqrt f≤x/m*sqrt D) := fun J=>not_lt_of_ge J.2 fee_sqrt_lt
  change m*f/x≤min (price (x/m) D τ) (price (x/m) D (sqrt f)+δ/m)
  unfold price
  rw [if_neg Y1,if_neg Y2,sq_sqrt f0.le]
  have K : m*f/x=f/(x/m) := by field_simp [M.ne',X.ne']; ring
  rw [K]
  apply le_min
  · have J : f≤τ^2 := by unfold f; exact sub_le_self _ (div_nonneg (mul_nonneg Δ B) (sq_nonneg m))
    have P := div_le_div_of_nonneg_right J (div_nonneg X.le M.le)
    linarith only [P,mul_nonneg (div_nonneg X.le M.le) D0]
  · linarith only [div_nonneg Δ M.le,mul_nonneg (div_nonneg X.le M.le) D0]

end FranklV22YZLateOuterTailRoot
#print axioms FranklV22YZLateOuterTailRoot.original_D2_tail_constrained
