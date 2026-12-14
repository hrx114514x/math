import Suite.PPTV23ReversiblePathSeries
import Suite.PPTV23PTTail

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem ptWord_from_ptLabel_pos (X : C) (h : (ptLabel X).PosSemidef) :
    (ptWord X).PosSemidef := by
  exact (h.transpose : ((ptLabel X)ᵀ).PosSemidef)

theorem composition_earlier_PPT (F G : L)
    (p : (ptWord (J F)).PosSemidef) (q : (J G).PosSemidef) :
    (ptWord (J (G.comp F))).PosSemidef := by
  apply ptWord_from_ptLabel_pos
  rw [entryContract_from_Choi,ptLabel_entryContract]
  exact entryContract_psd _ _ p.transpose q

theorem matrix_sum_psd_local {I : Type} (s : Finset I) (X : I→C)
    (h : ∀ i∈s,(X i).PosSemidef) : (∑ i∈s,X i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem finite_path_cp (F : I→I→L) (fp : ∀ i j,(J (F i j)).PosSemidef)
    (n : ℕ) (i j : I) : (J (stepPathBlocks F n i j)).PosSemidef := by
  classical
  induction n generalizing j with
  | zero =>
    unfold stepPathBlocks
    split_ifs
    · exact mapPower0_choi_psd (F i j) (fp i j) 0
    · simp [choi_linear_zero,Matrix.PosSemidef.zero]
  | succ n ih =>
    simp only [stepPathBlocks]
    change (ChoiLinear (∑ k,(F k j).comp (stepPathBlocks F n i k))).PosSemidef
    rw [map_sum]
    change (∑ k,J ((F k j).comp (stepPathBlocks F n i k))).PosSemidef
    apply matrix_sum_psd_local
    intro k _
    rw [entryContract_from_Choi]
    exact entryContract_psd _ _ (ih k) (fp k j)

theorem finite_marked_cut_ppt (F : I→I→L) (fp : ∀ i j,(J (F i j)).PosSemidef)
    (side : I→Prop)
    (cross : ∀ i j,side i → ¬side j → (ptWord (J (F i j))).PosSemidef)
    (n : ℕ) (i j : I) (hi : side i) (hj : ¬side j) :
    (ptWord (J (stepPathBlocks F n i j))).PosSemidef := by
  classical
  induction n generalizing j with
  | zero =>
    have e : i≠j := fun h => hj (h ▸ hi)
    simp [stepPathBlocks,e,choi_linear_zero,ptWord,Matrix.PosSemidef.zero]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    simp only [stepPathBlocks]
    change (wordVarianceTranspose (ChoiLinear (∑ k,(F k j).comp (stepPathBlocks F n i k)))).PosSemidef
    rw [map_sum,map_sum]
    apply matrix_sum_psd_local
    intro k _
    change (ptWord (J ((F k j).comp (stepPathBlocks F n i k)))).PosSemidef
    by_cases e : side k
    · rw [entryContract_from_Choi]
      exact (entryContract_ppt _ _ (finite_path_cp F fp n i k) (fp k j) (cross k j e hj)).2
    · exact composition_earlier_PPT _ _ (ih k e) (fp k j)

theorem reversible_readout_marked_cut_ppt (q : I→I→ℝ) (G : I→I→L)
    (d c t : ℝ) (hc : 0<c) (ht : 0≤t) (hu : ∀ i,sourceExitRate q i≤c)
    (hq : ∀ i j,0≤q i j) (gp : ∀ i j,(J (G i j)).PosSemidef)
    (side : I→Prop)
    (cut : ∀ i j,side i → ¬side j → (ptWord (J (uniformizedBlocks q G c i j))).PosSemidef)
    (i j : I) (hi : side i) (hj : ¬side j) :
    (ptWord (J (reversibleReadout q G d t i j))).PosSemidef := by
  let toPT := (wordVarianceTranspose (K:=A)).restrictScalars ℝ
  have s := (reversibleReadout_actual_path_series q G d c t hc.ne' i j).map
    toPT (LinearMap.continuous_of_finiteDimensional toPT)
  apply psd_hasSum_actual _ _ s
  intro n
  change (ptWord (poissonWeight (c*t) n•J (stepPathBlocks (uniformizedBlocks q G c) n i j))).PosSemidef
  change ((poissonWeight (c*t) n:ℂ)•ptWord (J (stepPathBlocks (uniformizedBlocks q G c) n i j))).PosSemidef
  exact LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ (mul_nonneg hc.le ht) n)
    (finite_marked_cut_ppt _ (uniformized_block_cp q G c hc hu hq gp) side cut n i j hi hj)

#print axioms reversible_readout_marked_cut_ppt
end
end LeanSuite.PPTSlot
