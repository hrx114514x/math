import Suite.PPTV23UniformShortCleanEstimate
import Suite.PPTV23SourceSingleExcursionWeight

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem sourceWalk_short_forward_strict_of_explicit_ratio (K : ℕ)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef ∧ (ptWord (J F)).PosSemidef)
    (rp : (J R).PosSemidef ∧ (ptWord (J R)).PosSemidef)
    (δ μ ν d c : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : 0≤ν) (hc : 0<c)
    (leaf : 0<leaves) (eqC : c=2*δ+(leaves:ℝ)*μ) (cv : μ+ν≤c)
    (i j : I) (l s : ℕ) (dist : i.val+l=j.val)
    (nomark : ∀ r : I,i.val<r.val → r.val≤j.val → ¬K∣r.val)
    (small : 2*δ<1)
    (smallTail : (2*δ)^(l+1)/(1-2*δ)≤δ^l/(l.factorial:ℝ))
    (big : 2*(Fintype.card A:ℝ)/(l.factorial:ℝ) < μ^2*(c-μ)^s/((s+2+l).factorial:ℝ)) :
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
    (ptWord (J (reversibleReadout q G d 1 (.inl i) (.inl j)))).PosDef := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
  let a := sourceUnmarkedRate K q c
  let aMain := sourceUnmarkedMain K q c
  let b := sourceTaggedChannel K q G c
  have q0 (u v : W) : 0≤q u v := sourceWalkRate_nonneg δ μ ν hd.le hm.le hn u v
  have hu (u : W) : sourceExitRate q u≤c := by
    cases u with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν hd.le u).trans_eq eqC.symm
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
  have eqr : 1-(leaves:ℝ)*μ/c=2*δ/c := by
    field_simp
    linarith
  have rows (u : I) : ∑ v,aMain u v≤2*δ/c :=
    (source_unmarked_main_row K δ μ ν c hd.le hm.le hn hc hu u).trans_eq eqr
  have ge (u v : I) (h1 : i.val≤u.val) (h2 : u.val+1=v.val) (h3 : v.val≤j.val) :
      aMain u v=δ/c := source_unmarked_main_forward K δ μ ν c u v h2 (nomark v (by omega) h3)
  have Aupper := uniform_short_clean_upper aMain δ c hd hc small (fun u v => an (.inl u) (.inl v)) rows
    (source_unmarked_main_no_shortcut K δ μ ν c) i j l dist ge
  have uA : unmarkedContinuousMass a c 1 (.inl i) (.inl j) = unmarkedContinuousMass aMain c 1 i j := by
    unfold unmarkedContinuousMass
    congr 1
    funext v
    rw [show pathMass a v (.inl i) (.inl j)=pathMass aMain v i j from
      (source_unmarked_path_main K q c v i).2 j]
  have halfTail := mul_le_mul_of_nonneg_left smallTail (Real.exp_pos (-c)).le
  have Aest : unmarkedContinuousMass a c 1 (.inl i) (.inl j) ≤ 2*Real.exp (-c)*(δ^l/(l.factorial:ℝ)) := by
    rw [uA]
    linarith [Aupper,halfTail]
  have Best := source_single_excursion_continuous_lower δ μ ν c hd.le hm.le hn hc leaf hu s l i j dist
  have Bgt := mul_lt_mul_of_pos_right big (mul_pos (Real.exp_pos (-c)) (pow_pos hd l))
  have est := mul_le_mul_of_nonneg_left Aest (show 0≤(Fintype.card A:ℝ) by positivity)
  have ratio : (Fintype.card A:ℝ)*unmarkedContinuousMass a c 1 (.inl i) (.inl j) <
      resetContinuousMass q sourceWalkIsReset c 1 (.inl i) (.inl j) := by
    calc
      _ ≤ (Fintype.card A:ℝ)*(2*Real.exp (-c)*(δ^l/(l.factorial:ℝ))) := est
      _ < Real.exp (-c)*(μ^2*(c-μ)^s*δ^l/((s+2+l).factorial:ℝ)) := by
        convert Bgt using 1 <;> ring
      _ ≤ _ := Best
  have props (u v : W) := sourceWalk_channel_properties K F R fu ru ft rt fp.1 rp.1 u v
  exact reversible_readout_strict_from_scalar_ratio q G sourceWalkIsReset d c 1 hc (by norm_num)
    q0 hu (sourceWalkChannel_resets K F R) (sourceWalkChannel_noreset_self K F R)
    (fun u v => (props u v).2.1) (fun u v => (props u v).1) a b an ac
    (source_tagged_PPT K F R q c hc q0 hu fp rp) (source_clean_step_split K F R q c)
    (.inl i) (.inl j) ratio

#print axioms sourceWalk_short_forward_strict_of_explicit_ratio
end
end LeanSuite.PPTSlot
