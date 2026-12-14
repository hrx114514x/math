import Suite.PPTV23SourceLeafSelfRatio
import Suite.PPTV23SourceLeafOffDiagonal
import Suite.PPTV23UniformReadoutTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem source_leaf_self_strict (K : ℕ)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef ∧ (ptWord (J F)).PosSemidef)
    (rp : (J R).PosSemidef ∧ (ptWord (J R)).PosSemidef)
    (δ μ ν d c : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : Real.log ((Fintype.card A:ℝ)+1)<ν) (hc : 0<c) (cu : 2*δ+(leaves:ℝ)*μ≤c) (cv : μ+ν≤c)
    (p : I×Fin leaves) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let G := sourceWalkChannel K F R
    (ptWord (J (reversibleReadout q G d 1 (.inr p) (.inr p)))).PosDef := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let G : W→W→L := sourceWalkChannel K F R
  let a := sourceUnmarkedRate K q c
  let b := sourceTaggedChannel K q G c
  have ν0 : 0≤ν := (Real.log_nonneg (by linarith [show 0≤(Fintype.card A:ℝ) by positivity])).trans hn.le
  have q0 (u v : W) : 0≤q u v := sourceWalkRate_nonneg δ μ ν hd.le hm.le ν0 u v
  have hu (u : W) : sourceExitRate q u≤c := by
    cases u with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν hd.le u).trans cu
    | inr u => dsimp only [q]; rw [sourceWalk_leaf_exit]; exact cv
  have ap (u v : W) : 0≤cleanUniformizedRate q sourceWalkIsReset c u v := by
    unfold cleanUniformizedRate
    apply add_nonneg <;> split <;>
      first | exact le_rfl | exact div_nonneg (q0 u v) hc.le |
        exact sub_nonneg.mpr ((div_le_one hc).mpr (hu u))
  have an (u v : W) : 0≤a u v := by
    unfold a sourceUnmarkedRate
    split
    · exact le_rfl
    · exact ap u v
  have ac (u v : W) : a u v≤cleanUniformizedRate q sourceWalkIsReset c u v := by
    unfold a sourceUnmarkedRate
    split
    · exact ap u v
    · exact le_rfl
  have ratio := source_leaf_self_scalar_ratio K δ μ ν c (Fintype.card A:ℝ) hd.le hm.le hn
    (by positivity) hc hu p
  have props (u v : W) := sourceWalk_channel_properties K F R fu ru ft rt fp.1 rp.1 u v
  exact reversible_readout_strict_from_scalar_ratio q G sourceWalkIsReset d c 1 hc (by norm_num)
    q0 hu (sourceWalkChannel_resets K F R) (sourceWalkChannel_noreset_self K F R)
    (fun u v => (props u v).2.1) (fun u v => (props u v).1) a b an ac
    (source_tagged_PPT K F R q c hc q0 hu fp rp) (source_clean_step_split K F R q c) (.inr p) (.inr p) ratio

#print axioms source_leaf_self_strict
end
end LeanSuite.PPTSlot
