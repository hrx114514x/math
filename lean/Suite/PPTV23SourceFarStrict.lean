import Suite.PPTV23SourceMarkedStrict
import Suite.PPTV23SourceMarkedBackward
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

theorem sourceWalk_marked_backward_strict (K e : ℕ) (mark : K∣e)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef) (ppt : (ptWord (J R)).PosSemidef)
    (δ μ ν d c t : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : 0≤ν) (hc : 0<c)
    (ht : 0<t) (leaf : 0<leaves) (cu : 2*δ+(leaves:ℝ)*μ≤c) (cv : μ+ν≤c)
    (i j : Fin (n+1)) (hi : e ≤ i.val) (hj : j.val<e) :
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
    (fun z => e≤(sourceWalkSite z).val) (.inl i) (.inl j) hi (not_le.mpr hj)
    (fun u v hu hv => sourceWalk_backward_clean_cut K e mark F R δ μ ν c hd.le hc ppt u v hu (not_le.mp hv))
    l path

theorem marked_multiple_between (K i j : ℕ) (hp : 0<K) (h : i+K≤j) :
    ∃ e,K∣e ∧ i<e ∧ e≤j := by
  let e := (i/K+1)*K
  have hm := Nat.mod_lt i hp
  have eq := Nat.mod_add_div i K
  have ee : e=K*(i/K)+K := by dsimp [e]; ring
  refine ⟨e,⟨i/K+1,mul_comm _ _⟩,?_,?_⟩
  · omega
  · omega

theorem sourceWalk_far_strictPPT (K : ℕ) (hp : 0<K)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef)
    (fpt : (ptWord (J F)).PosSemidef) (rpt : (ptWord (J R)).PosSemidef)
    (δ μ ν d c t : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : 0≤ν) (hc : 0<c)
    (ht : 0<t) (leaf : 0<leaves) (cu : 2*δ+(leaves:ℝ)*μ≤c) (cv : μ+ν≤c)
    (i j : Fin (n+1)) (far : i.val+K ≤ j.val ∨ j.val+K ≤ i.val) :
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
    (ptWord (J (reversibleReadout q G d t (.inl i) (.inl j)))).PosDef := by
  rcases far with left|right
  · obtain ⟨e,m,lo,hi⟩ := marked_multiple_between K i.val j.val hp left
    exact sourceWalk_marked_forward_strict K e m F R fu ru ft rt fp rp fpt δ μ ν d c t hd hm hn hc ht leaf cu cv i j lo hi
  · obtain ⟨e,m,lo,hi⟩ := marked_multiple_between K j.val i.val hp right
    exact sourceWalk_marked_backward_strict K e m F R fu ru ft rt fp rp rpt δ μ ν d c t hd hm hn hc ht leaf cu cv i j hi lo

#print axioms sourceWalk_far_strictPPT
end
end LeanSuite.PPTSlot
