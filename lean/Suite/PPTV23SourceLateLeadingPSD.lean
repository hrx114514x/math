import Suite.PPTV23SourceCleanShortest
import Suite.PPTV23SourceLeafOffDiagonal
import Suite.PPTV23ReversibleMarkedCut

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "D" => (depolarizeMap : L)

/-- The clean shortest Choi term is an actual PSD summand of the
fully uniformized endpoint, independent of all longer walks. -/
theorem source_late_subtract_shortest_psd (K : ℕ) (hk : 0<K)
    (F R : L) (fu : F 1=1) (ru : R 1=1)
    (ft : ∀ X,(F X).trace=X.trace) (rt : ∀ X,(R X).trace=X.trace)
    (fp : (J F).PosSemidef) (rp : (J R).PosSemidef)
    (δ μ ν d c t : ℝ) (hd : 0<δ) (hm : 0<μ) (hn : 0≤ν) (hc : 0<c) (ht : 0<t)
    (leaves0 : 0<leaves) (cu : 2*δ+(leaves:ℝ)*μ≤c) (cv : μ+ν≤c) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let G : W→W→L := sourceWalkChannel K F R
    let v : ℝ := Real.exp (-(c*t))*((δ*t)^n/(n.factorial:ℝ))
    (J (reversibleReadout q G d t (.inl (0:I)) (.inl (Fin.last n))) -
      v•J (mapPower0 F (n/K))).PosSemidef := by
  dsimp only
  let i : W := .inl (0:I)
  let j : W := .inl (Fin.last n)
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let G : W→W→L := sourceWalkChannel K F R
  let β := resetContinuousMass q sourceWalkIsReset c t i j
  let v : ℝ := Real.exp (-(c*t))*((δ*t)^n/(n.factorial:ℝ))
  let X := J (reversibleReadout q G d t i j)
  let Y := J (mapPower0 F (n/K))
  have qp := sourceWalkRate_nonneg (n:=n) (leaves:=leaves) δ μ ν hd.le hm.le hn
  have hu (u : W) : sourceExitRate q u≤c := by
    cases u with
    | inl u => exact (sourceWalk_main_exit_le δ μ ν hd.le u).trans cu
    | inr u => dsimp only [q]; rw [sourceWalk_leaf_exit]; exact cv
  have props (i j : W) := sourceWalk_channel_properties K F R fu ru ft rt fp rp i j
  have cs := reversible_clean_part_HasSum q G sourceWalkIsReset d c t hc ht.le qp hu
    (sourceWalkChannel_resets K F R) (sourceWalkChannel_noreset_self K F R)
    (fun u v => (props u v).2.1) (fun u v => (props u v).1) i j
  dsimp only at cs
  let term (p : ℕ) : C := poissonWeight (c*t) p•J (stepPathBlocks (sourceCleanFull K q F R c) p i j)
  have cs' : HasSum term (X-β•J D) := cs
  have te : term n=v•Y := by
    unfold term
    rw [show stepPathBlocks (sourceCleanFull K q F R c) n i j =
      ((δ/c:ℝ):ℂ)^n•mapPower0 F (n/K) from source_clean_minimal_late K hk δ μ ν c F R,
      choi_smul_linear,←Complex.ofReal_pow]
    change (poissonWeight (c*t) n)•((δ/c)^n•Y)=_
    rw [smul_smul]
    have eq : poissonWeight (c*t) n*(δ/c)^n=v := by
      unfold poissonWeight v
      rw [mul_pow,mul_pow,div_pow]
      field_simp
      ring
    rw [eq]
  have pterm (p : ℕ) : (term p).PosSemidef := by
    unfold term
    apply LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ (mul_nonneg hc.le ht.le) p)
    apply finite_path_cp
    intro u v
    unfold sourceCleanFull
    rw [choi_smul_linear]
    apply LeanSuite.GlueV10.real_smul_psd
    · unfold cleanUniformizedRate
      apply add_nonneg <;> split <;>
        first | exact le_rfl | exact div_nonneg (qp u v) hc.le |
          exact sub_nonneg.mpr ((div_le_one hc).mpr (hu u))
    · by_cases e : u=v
      · simpa [cleanUniformizedChannel,e] using mapPower0_choi_psd F fp 0
      · simpa [cleanUniformizedChannel,e] using (props u v).2.2
  have hS : HasSum (fun p : ℕ => if p=n then 0 else term p) (X-β•J D-v•Y) := by
    have h := cs'.sub (hasSum_ite_eq n (term n))
    rw [te] at h
    convert h using 1
    funext p
    by_cases e : p=n
    · subst p; simp [te]
    · simp [e]
  have pS := psd_hasSum_actual _ _ hS (fun p => by split <;> first | exact Matrix.PosSemidef.zero | exact pterm p)
  obtain ⟨r,path⟩ := source_all_reset_reach δ μ ν c hd hm hc leaves0 i j
  have betap : 0<β := resetContinuousMass_pos_of_resetPath q sourceWalkIsReset c t hc ht qp hu r i j path
  have dp : (β•J D).PosSemidef := LeanSuite.GlueV10.real_smul_psd β betap.le depolarize_choi_rational_ppt.1
  have e : (X-β•J D-v•Y)+β•J D=X-v•Y := by abel
  change (X-v•Y).PosSemidef
  rw [←e]
  exact pS.add dp

#print axioms source_late_subtract_shortest_psd
end
end LeanSuite.PPTSlot
