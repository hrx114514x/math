import Suite.FranklV22YZB18ActualCountEnvelope
import Suite.FranklV22YZB18CountMinimizer

namespace FranklV22YZB19UnconstrainedConcavity
open Real Set
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (sourceA bitEntropy_eq_bin)
open FranklV22YZB18LiteralIdentity (W K0)

noncomputable def fixedV (ell v p : ℝ) :=
  0.03*bitEntropy (p+(1/4)*(1-p)*v)+0.97*bitEntropy (p+(1/8)*(1-p)*v)-
    sourceA*(1-p)*bitEntropy v-ell*(1-p)*v

theorem fixedV_eq (ell v p : ℝ) : fixedV ell v p=W ell p ((1-p)*v) := by
  unfold fixedV W K0
  by_cases P : 1-p=0
  · simp [P]
  · rw [show (1-p)*v/(1-p)=v by field_simp [P]]
    rw [←mul_assoc ((1/4):ℝ),←mul_assoc ((1/8):ℝ),←mul_assoc ell,←mul_assoc sourceA]

theorem affine_cell (a v p : ℝ)
    (A : a∈Icc (0:ℝ) 1) (V : v∈Icc (0:ℝ) 1) (P : p∈Icc (0:ℝ) 1) :
    p+a*(1-p)*v∈Icc (0:ℝ) 1 := by
  have N := mul_nonneg (mul_nonneg A.1 (sub_nonneg.mpr P.2)) V.1
  have L := mul_le_mul_of_nonneg_right A.2 (sub_nonneg.mpr P.2)
  have L' := mul_le_of_le_one_right (mul_nonneg A.1 (sub_nonneg.mpr P.2)) V.2
  exact ⟨by linarith [P.1],by linarith only [L,L']⟩

theorem fixedV_concave {ell v : ℝ} (V : v∈Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fixedV ell v) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x X y Y a b A B AB
  simp only [smul_eq_mul]
  have h (c : ℝ) (C : c∈Icc (0:ℝ) 1) :
      a*bitEntropy (x+c*(1-x)*v)+b*bitEntropy (y+c*(1-y)*v) ≤
        bitEntropy (a*x+b*y+c*(1-(a*x+b*y))*v) := by
    have H := strictConcave_binEntropy.concaveOn.2 (affine_cell c v x C V X) (affine_cell c v y C V Y) A B AB
    simp only [bitEntropy_eq_bin]
    have L : a*(x+c*(1-x)*v)+b*(y+c*(1-y)*v)=
        a*x+b*y+c*(1-(a*x+b*y))*v := by linear_combination c*v*AB
    simpa only [L,smul_eq_mul] using H
  have A4 := mul_le_mul_of_nonneg_left (h (1/4) (by norm_num)) (show (0:ℝ)≤0.03 by norm_num)
  have A8 := mul_le_mul_of_nonneg_left (h (1/8) (by norm_num)) (show (0:ℝ)≤0.97 by norm_num)
  unfold fixedV
  have E : a*(sourceA*(1-x)*bitEntropy v+ell*(1-x)*v)+
      b*(sourceA*(1-y)*bitEntropy v+ell*(1-y)*v) =
      sourceA*(1-(a*x+b*y))*bitEntropy v+ell*(1-(a*x+b*y))*v := by
    linear_combination (sourceA*bitEntropy v+ell*v)*AB
  nlinarith only [A4,A8,E]

noncomputable def unφ (ell p : ℝ) := sInf ((fun v=> W ell p ((1-p)*v)) '' Icc (0:ℝ) 1)

theorem unconstrained_count_envelope_concave (ell : ℝ) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (unφ ell) := by
  have BD (p : ℝ) : BddBelow ((fun v=>W ell p ((1-p)*v)) '' Icc (0:ℝ) 1) :=
    (isCompact_Icc.image ((FranklV22YZB18CountMinimizer.continuous_W ell p).comp
      (continuous_const.mul continuous_id))).bddBelow
  refine ⟨convex_Icc _ _,?_⟩
  intro x X y Y a b A B AB
  simp only [smul_eq_mul]
  apply le_csInf
  · exact ⟨_,0,by norm_num,rfl⟩
  · rintro z ⟨v,V,rfl⟩
    have X' : unφ ell x≤W ell x ((1-x)*v) := csInf_le (BD x) ⟨v,V,rfl⟩
    have Y' : unφ ell y≤W ell y ((1-y)*v) := csInf_le (BD y) ⟨v,V,rfl⟩
    have H := (fixedV_concave (ell:=ell) V).2 X Y A B AB
    simp only [smul_eq_mul,fixedV_eq] at H
    exact (add_le_add (mul_le_mul_of_nonneg_left X' A) (mul_le_mul_of_nonneg_left Y' B)).trans H

end FranklV22YZB19UnconstrainedConcavity
#print axioms FranklV22YZB19UnconstrainedConcavity.unconstrained_count_envelope_concave

