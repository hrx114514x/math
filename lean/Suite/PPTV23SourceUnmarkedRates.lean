import Suite.PPTV23SourceFarStrict
import Suite.PPTV23ReversibleScalarRatioReadout
import Suite.PPTV23UniformCleanMain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

def sourceWalkMark (K : ℕ) (i j : W) : Prop :=
  match i,j with
  | .inl i,.inl j => (i.val+1=j.val ∧ K∣j.val) ∨ (j.val+1=i.val ∧ K∣i.val)
  | _,_ => False

instance (K : ℕ) (i j : W) : Decidable (sourceWalkMark K i j) := by
  cases i <;> cases j <;> unfold sourceWalkMark <;> infer_instance

def sourceUnmarkedRate (K : ℕ) (q : W→W→ℝ) (c : ℝ) (i j : W) : ℝ :=
  if sourceWalkMark K i j then 0 else cleanUniformizedRate q sourceWalkIsReset c i j

variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

def sourceTaggedChannel (K : ℕ) (q : W→W→ℝ) (G : W→W→L) (c : ℝ) (i j : W) : L :=
  if sourceWalkMark K i j then (cleanUniformizedRate q sourceWalkIsReset c i j:ℂ)•G i j else 0

theorem source_clean_step_split (K : ℕ) (F R : L) (q : W→W→ℝ) (c : ℝ) (i j : W) :
    let G := sourceWalkChannel K F R
    (cleanUniformizedRate q sourceWalkIsReset c i j:ℂ)•cleanUniformizedChannel G i j =
    walkIdentityUnmarked (sourceUnmarkedRate K q c) (sourceTaggedChannel K q G c) i j := by
  dsimp only [walkIdentityUnmarked,sourceUnmarkedRate,sourceTaggedChannel]
  by_cases h : sourceWalkMark K i j
  · have ne : i≠j := by
      intro e
      subst j
      cases i with
      | inr i => exact h
      | inl i =>
        change (i.val+1=i.val ∧ K∣i.val) ∨ (i.val+1=i.val ∧ K∣i.val) at h
        rcases h with h|h <;> have a := h.1 <;> omega
    simp [h,cleanUniformizedChannel,ne]
  · simp only [h,if_false,add_zero]
    by_cases e : i=j
    · simp [cleanUniformizedChannel,e]
    · cases i with
      | inr i =>
        cases j <;> simp [cleanUniformizedRate,sourceWalkIsReset,e]
      | inl i =>
        cases j with
        | inr j => simp [cleanUniformizedRate,sourceWalkIsReset,e]
        | inl j =>
          simp only [sourceWalkMark,not_or] at h
          simp [cleanUniformizedChannel,e,sourceWalkChannel,h.1,h.2]

theorem source_tagged_PPT (K : ℕ) (F R : L) (q : W→W→ℝ) (c : ℝ)
    (hc : 0<c) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (fp : (J F).PosSemidef ∧ (ptWord (J F)).PosSemidef)
    (rp : (J R).PosSemidef ∧ (ptWord (J R)).PosSemidef) (i j : W) :
    let P := sourceTaggedChannel K q (sourceWalkChannel K F R) c
    (J (P i j)).PosSemidef ∧ (ptWord (J (P i j))).PosSemidef := by
  dsimp only [sourceTaggedChannel]
  by_cases h : sourceWalkMark K i j
  · rw [if_pos h,choi_smul_linear,ptWord_smul]
    have w : 0≤cleanUniformizedRate q sourceWalkIsReset c i j := by
      unfold cleanUniformizedRate
      apply add_nonneg
      · split <;> simp [div_nonneg (hq i j) hc.le]
      · split <;> simp [sub_nonneg.mpr ((div_le_one hc).mpr (hu i))]
    have props : (J (sourceWalkChannel K F R i j)).PosSemidef ∧
        (ptWord (J (sourceWalkChannel K F R i j))).PosSemidef := by
      cases i with
      | inr i => exact False.elim (by cases j <;> exact h)
      | inl i =>
        cases j with
        | inr j => exact False.elim h
        | inl j =>
          change (i.val+1=j.val ∧ K∣j.val) ∨ (j.val+1=i.val ∧ K∣i.val) at h
          rcases h with ⟨he,hk⟩|⟨he,hk⟩
          · rw [sourceWalkChannel_forward K F R i j he hk]
            exact fp
          · rw [sourceWalkChannel_backward K F R i j he hk]
            exact rp
    exact ⟨LeanSuite.GlueV10.real_smul_psd _ w props.1,LeanSuite.GlueV10.real_smul_psd _ w props.2⟩
  · rw [if_neg h,choi_linear_zero]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩

#print axioms source_clean_step_split
#print axioms source_tagged_PPT
end
end LeanSuite.PPTSlot
