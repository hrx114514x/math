import Suite.FKSGroupGainCleanTwoSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

def TolerantSamplingDraw.gainMeanOrdinary
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) : ℝ :=
  (∑ c∈A.gainAllTieChoices,gainRobustOrdinary ed (A.kept c) e)/(A.gainAllTieChoices.card:ℝ)

theorem TolerantSamplingDraw.gain_mean_ordinary_bound
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : 2≤(ed e).card) :
    A.gainMeanOrdinary e≤2/3 := by
  have Hpos : (0:ℝ)<A.gainAllTieChoices.card := by exact_mod_cast A.gainAllTieChoices_nonempty.card_pos
  have H := Finset.sum_le_sum (s:=A.gainAllTieChoices) (f:=fun c=>gainRobustOrdinary ed (A.kept c) e)
    (g:=fun _=>(2/3:ℝ)) (fun c _=>gain_ordinary_robust_le_two_thirds ed (A.kept c) e he)
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  unfold TolerantSamplingDraw.gainMeanOrdinary
  apply (div_le_iff₀ Hpos).mpr
  simpa only [mul_comm] using H

theorem TolerantSamplingDraw.gain_mean_ordinary_strict
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : A.isStrict e) :
    A.gainMeanOrdinary e=0 := by
  simp only [TolerantSamplingDraw.gainMeanOrdinary,A.gain_strict_ordinary_zero e he,
    Finset.sum_const_zero,zero_div]

/-- The literal robust ordinary cost on the two endpoints is at most
13/14, for true uniform first-partition choices. -/
theorem TolerantSamplingDraw.gain_clean_two_side_ordinary_bound
    (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (side : Finset E) (e f g : E)
    (hu : blockers ed (priceHigh h τ s) e ∪ blockers ed (priceHigh h τ s) f=side)
    (hi : blockers ed (priceHigh h τ s) e ∩ blockers ed (priceHigh h τ s) f={g})
    (hW : (∑ j∈side,h j)-(h e+h f)≤2*σ*τ)
    (hEu : A.usable e) (hFu : A.usable f)
    (hEn : A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hFn : A.offset f∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (he : 2≤(ed e).card) (hf : 2≤(ed f).card) :
    A.gainMeanOrdinary e+A.gainMeanOrdinary f≤13/14 := by
  by_cases HE : A.isStrict e
  · rw [A.gain_mean_ordinary_strict e HE,zero_add]
    exact (A.gain_mean_ordinary_bound f hf).trans (by norm_num)
  by_cases HF : A.isStrict f
  · rw [A.gain_mean_ordinary_strict f HF,add_zero]
    exact (A.gain_mean_ordinary_bound e he).trans (by norm_num)
  obtain ⟨TE,TF⟩ := A.gain_clean_two_side_both_tied side e f g hu hi hW hEu hFu hEn hFn HE HF
  have H := add_le_add (A.gain_tied_fee_cap e TE he) (A.gain_tied_fee_cap f TF hf)
  exact H.trans (by norm_num)

#print axioms TolerantSamplingDraw.gain_clean_two_side_ordinary_bound
end
end FKS
