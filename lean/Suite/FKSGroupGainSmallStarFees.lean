import Suite.FKSGroupGainCleanTwoActual
import Suite.FKSGroupGainDirtyMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.gain_nonrejected_ordinary
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E)
    (he : 2 ≤ (ed e).card) (hu : A.usable e) (hw : A.offset e ≤ ℓ*τ) :
    A.gainMeanOrdinary e ≤ 13/28 := by
  by_cases H : A.isStrict e
  · rw [A.gain_mean_ordinary_strict e H]; norm_num
  · exact A.gain_tied_fee_cap e ⟨hu,le_of_not_gt (fun h=>H ⟨hu,h⟩),hw⟩ he

theorem TolerantSamplingDraw.gain_ordinary_sum_with_nonrejected
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E) (e : E)
    (he : e∈U) (hrank : ∀ f∈U,2 ≤ (ed f).card) (hu : A.usable e) (hw : A.offset e ≤ ℓ*τ) :
    (∑ f∈U,A.gainMeanOrdinary f) ≤ (2/3:ℝ)*((U.card:ℝ)-1)+13/28 := by
  classical
  have H := Finset.sum_erase_add U (A.gainMeanOrdinary) he
  have HH : (∑ f∈U.erase e,A.gainMeanOrdinary f) ≤ (2/3:ℝ)*((U.erase e).card:ℝ) := by
    calc
      _  ≤  ∑ _f∈U.erase e,(2/3:ℝ) := Finset.sum_le_sum (fun f hf=>
        A.gain_mean_ordinary_bound f (hrank f (Finset.mem_of_mem_erase hf)))
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  rw [Finset.card_erase_of_mem he,Nat.cast_sub (Finset.card_pos.mpr ⟨e,he⟩),Nat.cast_one] at HH
  have HE := A.gain_nonrejected_ordinary e (hrank e he) hu hw
  linarith only [H,HH,HE]

theorem TolerantSamplingDraw.gain_ordinary_rank_three
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (h3 : 3 ≤ (ed e).card) :
    A.gainMeanOrdinary e ≤ 13/21 := by
  have hnum : (3:ℝ) ≤ (ed e).card := by exact_mod_cast h3
  have HS := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 3) hnum
  norm_num [starSurcharge] at HS
  have HB (c : E→Option V) : gainRobustOrdinary ed (A.kept c) e ≤ 13/21 := by
    unfold gainRobustOrdinary
    rw [linearSurcharge,star_card_surcharge ((by decide : 1 ≤ 3).trans h3)]
    split
    · norm_num
    · unfold starSurcharge
      linarith only [HS]
  have HC : (0:ℝ)<A.gainAllTieChoices.card := by exact_mod_cast A.gainAllTieChoices_nonempty.card_pos
  unfold TolerantSamplingDraw.gainMeanOrdinary
  apply (div_le_iff₀ HC).mpr
  have H := Finset.sum_le_sum (s:=A.gainAllTieChoices) (f:=fun c=>gainRobustOrdinary ed (A.kept c) e)
    (g:=fun _=>(13/21:ℝ)) (fun c _=>HB c)
  simpa [nsmul_eq_mul,mul_comm] using H

theorem gain_star_four_nonrejected_margin
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E) (e : E) (residual : ℝ)
    (h3 : U.card=3) (he : e∈U) (hrank : ∀ f∈U,2 ≤ (ed f).card)
    (hu : A.usable e) (hw : A.offset e ≤ ℓ*τ) (hRes : residual ≤ 1/5) :
    (1/420:ℝ) ≤ 2-((∑ f∈U,A.gainMeanOrdinary f)+residual) := by
  have H := A.gain_ordinary_sum_with_nonrejected U e he hrank hu hw
  rw [h3] at H
  norm_num at H ⊢
  linarith only [H,hRes]

theorem gain_star_five_nonrejected_margin
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E) (e : E) (residual : ℝ)
    (h4 : U.card=4) (he : e∈U) (hrank : ∀ f∈U,2 ≤ (ed f).card)
    (hu : A.usable e) (hw : A.offset e ≤ ℓ*τ) (hRes : residual ≤ 1/3) :
    (2/3:ℝ)-13/28 ≤ 3-((∑ f∈U,A.gainMeanOrdinary f)+residual) := by
  have H := A.gain_ordinary_sum_with_nonrejected U e he hrank hu hw
  rw [h4] at H
  norm_num at H ⊢
  linarith only [H,hRes]

#print axioms gain_star_four_nonrejected_margin
#print axioms gain_star_five_nonrejected_margin
end
end FKS
