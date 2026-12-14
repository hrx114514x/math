import Suite.PPTV23ReversibleMarkedCut
import Suite.PPTV23ReversibleResetReach

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem reversible_marked_readout_strictPPT (q : I→I→ℝ) (G : I→I→L)
    (reset : I→I→Bool) (d c t : ℝ)
    (hc : 0<c) (ht : 0<t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (gR : ∀ i j,reset i j=true → G i j=D)
    (gdiag : ∀ i,reset i i=false → G i i=LinearMap.id)
    (gt : ∀ i j X,(G i j X).trace=X.trace) (gu : ∀ i j,G i j 1=1)
    (gp : ∀ i j,(J (G i j)).PosSemidef)
    (side : I→Prop) (i j : I) (hi : side i) (hj : ¬side j)
    (cut : ∀ u v,side u → ¬side v →
      (ptWord (J ((cleanUniformizedRate q reset c u v:ℂ)•cleanUniformizedChannel G u v))).PosSemidef)
    (n : ℕ)
    (path : ScalarResetPath (cleanUniformizedRate q reset c) (resetUniformizedRate q reset c) i n j) :
    (ptWord (J (reversibleReadout q G d t i j))).PosDef := by
  let a := cleanUniformizedRate q reset c
  let F i j := (a i j:ℂ)•cleanUniformizedChannel G i j
  let R := resetContinuousMass q reset c t i j
  let W := J (reversibleReadout q G d t i j)
  have Rp : 0<R := resetContinuousMass_pos_of_resetPath q reset c t hc ht hq hu n i j path
  have ap (i j : I) : 0≤a i j := by
    unfold a cleanUniformizedRate
    apply add_nonneg
    · split <;> simp [div_nonneg (hq i j) hc.le]
    · split <;> simp [sub_nonneg.mpr ((div_le_one hc).mpr (hu i))]
  have fp (i j : I) : (J (F i j)).PosSemidef := by
    unfold F
    rw [choi_smul_linear]
    apply LeanSuite.GlueV10.real_smul_psd _ (ap i j)
    by_cases h : i=j
    · simpa [cleanUniformizedChannel,h] using mapPower0_choi_psd (G i j) (gp i j) 0
    · simpa [cleanUniformizedChannel,h] using gp i j
  let toPT := (wordVarianceTranspose (K:=A)).restrictScalars ℝ
  have s := (reversible_clean_part_HasSum q G reset d c t hc ht.le hq hu gR gdiag gt gu i j).map
    toPT (LinearMap.continuous_of_finiteDimensional toPT)
  have ps : (ptWord (W-R•J D)).PosSemidef := by
    apply psd_hasSum_actual _ _ s
    intro n
    change ((poissonWeight (c*t) n:ℂ)•ptWord (J (stepPathBlocks F n i j))).PosSemidef
    exact LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ (mul_nonneg hc.le ht.le) n)
      (finite_marked_cut_ppt F fp side cut n i j hi hj)
  have z : ptWord (W-R•J D)=ptWord W-R•J D := by
    change ptWord W-((R:ℝ):ℂ)•ptWord (J D)=_
    rw [depolarize_choi_rational_ppt.2.1]
    rfl
  rw [z] at ps
  have addP : (R•J D).PosDef := by
    rw [depolarizeMap_choi]
    let c := R*((Fintype.card A:ℝ)⁻¹)
    have k : 0<c := by dsimp [c]; positivity
    change (((R:ℝ):ℂ)•((Fintype.card A:ℂ)⁻¹•(1:C))).PosDef
    rw [smul_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul]
    change ((c:ℂ)•(1:C)).PosDef
    rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.PosDef.diagonal
    intro _
    exact Complex.pos_iff.mpr ⟨k,by simp⟩
  simpa using Matrix.PosDef.posSemidef_add ps addP

#print axioms reversible_marked_readout_strictPPT
end
end LeanSuite.PPTSlot
