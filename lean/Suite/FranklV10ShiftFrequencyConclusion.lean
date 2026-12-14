import Suite.FranklV10ShiftDilutionLaw

namespace FranklV10ShiftFrequencyConclusion
open Finset Real FranklV10ShiftDilutionLaw FranklV10ShiftRegularization FranklV10ShiftDilution
open FranklV10ShiftRows FranklV10ShiftSmoothedLaw FranklV10ShiftSmoothing FranklV10ShiftSmoothRates
open FranklV10ShiftTensor FranklV10Coupling
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Actual tensor-plus-empty dilution. The equal-frequency premise is explicit;
the proof constructs the diluted finite probability law for every positive k. -/
theorem actual_diluted_frequency (F : Finset (Word I)) (m c g : ℝ)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i => x i || y i)∈F)
    (hN : 1<F.card) (hm : 0<m)
    (hmF : ∀ i,rate (uniformOn F) (fun x => x i)≤m)
    (hc : 0<c) (hc' : c<1/2) (hg : 0<g)
    (hregular : ∀ (J : Type u) [Fintype J] [DecidableEq J], EqualFrequencyEstimate J c g) :
    c*(1+g)≤m := by
  have hN' : 1<(F.card:ℝ) := by exact_mod_cast hN
  apply dilution_rate_bound hc hm hg
  apply tensor_empty_log_bound hN'
  intro k hk
  have hF₁ : F.Nonempty := Finset.card_pos.mp (by omega)
  let U := uniformOn F
  let T := tensorMass U k
  let E := uniformOn ({zeroRows I k} : Finset (Fin k→Word I))
  let t := min 1 (c/m)
  let P := mixLaw t E T
  have hU₀ : ∀ x,0≤U x := uniformOn_nonneg _
  have hU : ∑ x,U x=1 := uniformOn_normalized _ hF₁
  have hT₀ (x : Fin k→Word I) : 0≤T x := prod_nonneg (fun r _ => hU₀ (x r))
  have hT := tensor_normalized U hU k
  have hE₀ : ∀ x,0≤E x := uniformOn_nonneg _
  have hE : ∑ x,E x=1 := uniformOn_normalized _ ⟨_,mem_singleton_self _⟩
  have ht₀ : 0≤t := le_min zero_le_one (div_nonneg hc.le hm.le)
  have ht₁ : t≤1 := min_le_left _ _
  have htM : t*m≤c := (le_div_iff₀ hm).mp (min_le_right _ _)
  have hP₀ := mixLaw_nonneg ht₀ ht₁ hE₀ hT₀
  have hP := mixLaw_normalized t E T hE hT
  have hPS (x : Fin k→Word I) (hx : x∉smoothedSupport F k) : P x=0 := by
    have hTx : T x=0 := tensor_zero_off_baseRows F k U (fun x hx => if_neg hx) x
      (fun h => hx (mem_insert_of_mem h))
    have hEx : E x=0 := by
      have h : x∉({zeroRows I k} : Finset (Fin k→Word I)) := by
        intro h
        exact hx (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
      exact if_neg h
    simp [P,mixLaw,hTx,hEx]
  have hPC (r : Fin k) (i : I) : rate P (fun x => x r i)≤c := by
    unfold P
    rw [rate_mix,show rate E (fun x => x r i)=0 from empty_rate k r i,
      show rate T (fun x => x r i)=rate U (fun x => x i) from tensor_rate U hU r i,
      mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left (hmF i) ht₀).trans htM
  have hR := weighted_rows_bound F P c g hF hP₀ hP hPS hPC hc hc' (by linarith) (hregular (Fin k×I))
  have hH := mixture_entropy_concave ht₀ ht₁ E T hE₀ hT₀ hE hT
  have hH₀ := mul_nonneg (sub_nonneg.mpr ht₁) (categorical_entropy_nonneg E hE₀ hE)
  have hHE : t*categoricalEntropy T≤categoricalEntropy P := by linarith only [hH,hH₀]
  have hHN : categoricalEntropy T=(k:ℝ)*log (F.card:ℝ) := by
    unfold T
    rw [tensor_entropy_additive U hU k,show categoricalEntropy U=log (F.card:ℝ) from entropy_uniformOn F hF₁]
  rw [hHN] at hHE
  exact (show (1+g)*t*(k:ℝ)*log (F.card:ℝ)=(1+g)*(t*((k:ℝ)*log (F.card:ℝ))) by ring) ▸
    ((mul_le_mul_of_nonneg_left hHE (by linarith)).trans hR)

theorem shift_exact_frequency_conclusion (F : Finset (Word I)) (m : ℝ)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i => x i || y i)∈F)
    (hN : 1<F.card) (hm : 0<m)
    (hmF : ∀ i,rate (uniformOn F) (fun x => x i)≤m)
    (hregular : ∀ (J : Type u) [Fintype J] [DecidableEq J],
      EqualFrequencyEstimate J 0.3888 FranklV10ShiftAssembly.g) :
    0.388801100304≤m := by
  rw [←FranklV10ShiftAssembly.exact_dilution_constant]
  exact actual_diluted_frequency F m _ _ hF hN hm hmF (by norm_num) (by norm_num)
    (by norm_num [FranklV10ShiftAssembly.g]) hregular

end
end FranklV10ShiftFrequencyConclusion
#print axioms FranklV10ShiftFrequencyConclusion.actual_diluted_frequency
#print axioms FranklV10ShiftFrequencyConclusion.shift_exact_frequency_conclusion
