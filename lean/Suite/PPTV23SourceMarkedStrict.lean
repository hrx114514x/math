import Suite.PPTV23SourceMarkedCut
import Suite.PPTV23SourceResetReach

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "W" => sourceWalkVertex n leaves
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "D" => (depolarizeMap : L)

theorem sourceWalk_marked_forward_strict (K e : ℕ) (mark : K∣e)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef) (ppt : (ptWord (J F)).PosSemidef)
    (δ μ ν d c t : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : 0≤ν) (hc : 0<c)
    (ht : 0<t) (leaf : 0<leaves) (cu : 2*δ+(leaves:ℝ)*μ≤c) (cv : μ+ν≤c)
    (i j : Fin (n+1)) (hi : i.val<e) (hj : e≤j.val) :
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
    (ptWord (J (reversibleReadout q G d t (.inl i) (.inl j)))).PosDef := by
  dsimp only
  let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
  let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
  have hu (w : W) : sourceExitRate q w≤c := by
    cases w with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν hd.le u).trans cu
    | inr u => dsimp only [q]; rw [sourceWalk_leaf_exit]; exact cv
  have prop (u v : W) := sourceWalk_channel_properties K F R fu ru ft rt fp rp u v
  obtain ⟨l,path⟩ := sourceWalk_resetPath_from_main δ μ ν c hd hm hc leaf i j
  exact reversible_marked_readout_strictPPT q G sourceWalkIsReset d c t hc ht
    (sourceWalkRate_nonneg δ μ ν hd.le hm.le hn) hu
    (sourceWalkChannel_resets K F R) (sourceWalkChannel_noreset_self K F R)
    (fun u v => (prop u v).2.1) (fun u v => (prop u v).1) (fun u v => (prop u v).2.2)
    (fun z => (sourceWalkSite z).val<e) (.inl i) (.inl j) hi (not_lt.mpr hj)
    (fun u v hu hv => sourceWalk_forward_clean_cut K e mark F R δ μ ν c hd.le hc ppt u v hu (not_lt.mp hv))
    l path

#print axioms sourceWalk_marked_forward_strict
end
end LeanSuite.PPTSlot
