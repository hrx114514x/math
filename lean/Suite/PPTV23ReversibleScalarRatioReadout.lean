import Suite.PPTV23ReversibleIdentityRatio

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

def unmarkedContinuousMass (a : I→I→ℝ) (c t : ℝ) (i j : I) : ℝ :=
  ∑' n,poissonWeight (c*t) n*pathMass a n i j

theorem pathMass_monotone (a b : I→I→ℝ) (ap : ∀ i j,0≤a i j)
    (ab : ∀ i j,a i j≤b i j) (n : ℕ) (i j : I) :
    pathMass a n i j≤pathMass b n i j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [pathMass]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul (ab k j) (ih k)
      (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i k).1 ((ap k j).trans (ab k j))

theorem reversible_readout_strict_from_scalar_ratio (q : I→I→ℝ) (G : I→I→L)
    (reset : I→I→Bool) (d c t : ℝ)
    (hc : 0<c) (ht : 0≤t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (gR : ∀ i j,reset i j=true → G i j=D)
    (gdiag : ∀ i,reset i i=false → G i i=LinearMap.id)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (gu : ∀ i j,G i j 1=1)
    (a : I→I→ℝ) (P : I→I→L) (ap : ∀ i j,0≤a i j)
    (ac : ∀ i j,a i j≤cleanUniformizedRate q reset c i j)
    (tag : ∀ i j,(J (P i j)).PosSemidef ∧ (ptWord (J (P i j))).PosSemidef)
    (splitC : ∀ i j,(cleanUniformizedRate q reset c i j:ℂ)•cleanUniformizedChannel G i j =
      walkIdentityUnmarked a P i j)
    (i j : I) (ratio : (Fintype.card A:ℝ)*unmarkedContinuousMass a c t i j <
      resetContinuousMass q reset c t i j) :
    (ptWord (J (reversibleReadout q G d t i j))).PosDef := by
  let B := resetContinuousMass q reset c t i j
  let V := unmarkedContinuousMass a c t i j
  let W := J (reversibleReadout q G d t i j)
  have c0 n : 0≤pathMass a n i j := (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i j).1
  have c1 n : pathMass a n i j≤1 := by
    have e := uniformized_pathMass_split_bounds q reset c hc hq hu n i j
    have f := pathMass_monotone a _ ap ac n i j
    linarith [e.2.1,e.2.2]
  have w n := poissonWeight_nonneg (c*t) (mul_nonneg hc.le ht) n
  have sm : Summable (fun n => poissonWeight (c*t) n*pathMass a n i j) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (w n) (c0 n))
      (fun n => mul_le_of_le_one_right (w n) (c1 n)) (poissonWeight_summable _)
  have Vp : 0≤V := tsum_nonneg (fun n => mul_nonneg (w n) (c0 n))
  have sf : (fun i j => (cleanUniformizedRate q reset c i j:ℂ)•cleanUniformizedChannel G i j) =
      walkIdentityUnmarked a P := funext fun i => funext (splitC i)
  have s := reversible_clean_part_HasSum q G reset d c t hc ht hq hu gR gdiag gt gu i j
  dsimp only at s
  rw [sf] at s
  simp_rw [walk_split_identity_tagged,choi_add_linear,choi_smul_linear] at s
  have vv : HasSum (fun n => (poissonWeight (c*t) n*pathMass a n i j) • J (LinearMap.id:L))
      (V•J (LinearMap.id:L)) := sm.hasSum.smul_const _
  have z := s.sub vv
  have tagged : HasSum (fun n => poissonWeight (c*t) n•J (walkTaggedPPTPart a P n i j))
      (W-B•J D-V•J (LinearMap.id:L)) := by
    convert z using 1
    funext n
    let x := poissonWeight (c*t) n
    let y := pathMass a n i j
    let H := J (LinearMap.id:L)
    let U := J (walkTaggedPPTPart a P n i j)
    change x•U=x•(y•H+U)-(x*y)•H
    rw [smul_add,mul_smul,add_sub_cancel_left]
  let PT := (wordVarianceTranspose (K:=A)).restrictScalars ℝ
  have z := tagged.map PT (LinearMap.continuous_of_finiteDimensional PT)
  have ps : (ptWord (W-B•J D-V•J (LinearMap.id:L))).PosSemidef := by
    apply psd_hasSum_actual _ _ z
    intro n
    change ((poissonWeight (c*t) n:ℂ)•ptWord (J (walkTaggedPPTPart a P n i j))).PosSemidef
    exact LeanSuite.GlueV10.real_smul_psd _ (w n) (walk_tagged_PPT a P ap tag n i j).2
  have pp := strictPPT_identity_ratio V B Vp ratio
  have e : ptWord (W-B•J D-V•J (LinearMap.id:L)) +
      ptWord ((V:ℂ)•J (LinearMap.id:L)+(B:ℂ)•J D) = ptWord W := by
    change ptWord (W-((B:ℂ)•J D)-((V:ℂ)•J (LinearMap.id:L))) +
      ptWord ((V:ℂ)•J (LinearMap.id:L)+(B:ℂ)•J D) = _
    rw [← ptWord_add]
    have h : W-((B:ℂ)•J D)-((V:ℂ)•J (LinearMap.id:L))+
        ((V:ℂ)•J (LinearMap.id:L)+(B:ℂ)•J D)=W := by abel
    rw [h]
  rw [← e]
  exact Matrix.PosDef.posSemidef_add ps pp

#print axioms reversible_readout_strict_from_scalar_ratio
end
end LeanSuite.PPTSlot
