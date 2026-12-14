import Suite.FranklS31AllOriginalRankDebits

namespace FranklS31OriginalDebitDifference
open Set
open FranklS31RowOneRankDebit
open FranklS31AllOriginalRankDebits
noncomputable def slopeValues (slope : ℝ) : Set ℝ := (fun v=>slope*v-aR v) '' Set.Icc (0:ℝ) base

noncomputable def exactDebit (κ : ℝ) : ℝ :=
    2.12392*(sSup (slopeValues κ)-sSup (slopeValues 0.014))

theorem baseline_nonneg : 0≤sSup (slopeValues 0.014) := by
  have h0 : (0:ℝ)∈Set.Icc 0 base := by norm_num [base,sR]
  have B : BddAbove (slopeValues 0.014) := by
    refine ⟨1,?_⟩
    rintro y ⟨v,hv,rfl⟩
    have h := FranklV22YZLateRankConjugate.original_rank_conjugate_cap_00009 (v:=v) hv
    change (2.12392:ℝ)*(0.014*v-aR v)<_ at h
    linarith
  have H0 : (0:ℝ)∈slopeValues 0.014 := by
    refine ⟨0,h0,?_⟩
    unfold aR FranklV22YZLateRankConjugate.adjustedRank
    simp
  exact le_csSup B H0

theorem exact_seven_debit_upper (j : Fin 7) :
    exactDebit ((originalSeven j).κ:ℝ) ≤ ((originalSeven j).upperDebit:ℝ) := by
  let P := originalSeven j
  have h0 : (0:ℝ)∈Set.Icc 0 base := by norm_num [base,sR]
  have HU : sSup (slopeValues (P.κ:ℝ))≤(P.upperDebit:ℝ)/(2.12392:ℝ) := by
    refine csSup_le ⟨_,⟨0,h0,rfl⟩⟩ ?_
    rintro y ⟨v,hv,rfl⟩
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2.12392)).2 (by
      rw [mul_comm]
      exact actual_seven_row_S31_rank_debit_uniform j hv)
  have HU' := (le_div_iff₀ (by norm_num : (0:ℝ)<2.12392)).1 HU
  change 2.12392*(sSup (slopeValues (P.κ:ℝ))-sSup (slopeValues 0.014))≤(P.upperDebit:ℝ)
  linarith only [HU',baseline_nonneg]

theorem actual_row_four_debit_upper : exactDebit (0.2227384:ℝ)≤0.02372 := by
  have H := exact_seven_debit_upper (3:Fin 7)
  have EK : (originalSeven (3:Fin 7)).κ=(0.2227384:ℚ) := by decide +kernel
  have EU : (originalSeven (3:Fin 7)).upperDebit=(0.02372:ℚ) := by decide +kernel
  rw [EK,EU] at H
  norm_num at H ⊢
  exact H


end FranklS31OriginalDebitDifference
#print axioms FranklS31OriginalDebitDifference.exact_seven_debit_upper
#print axioms FranklS31OriginalDebitDifference.actual_row_four_debit_upper
