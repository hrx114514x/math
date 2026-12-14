import Suite.FKSSamplingActualThirdMarks
import Suite.FKSSamplingStableMarginAlgebra

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq

/-- Distinct marked original components consume distinct vertices on an
original side, even when the eligible mark depends jointly on all
three actual samples. We use a harmless factor two rather than assume
symmetry of the chosen replacement classes. -/
theorem actual_sampling_mark_transfer (ed : E → Finset V) (h : E → ℝ) (τ : ℝ)
    (p : Finset E → ℝ) (hp : ∀ m,0 ≤ p m) (hP : (∑ m,p m)=1)
    (base qualify : ∀ s t : Finset E, Finset (highComponentType ed h τ s t))
    (good : ∀ s t : Finset E,Finset E → highComponentType ed h τ s t → Bool)
    (mark : ∀ s t : Finset E,Finset E → highComponentType ed h τ s t → highComponentVertex h τ s t)
    (c : ℝ) (hGood : ∀ s t C,C∈base s t → c ≤ ∑ u,if good s t u C = true then p u else 0)
    (hOwn : ∀ s t u C,C∈base s t → good s t u C=true → 
      linkComponentMk ed (priceHigh h τ s) (priceHigh h τ t) (mark s t u C)=C)
    (hAv : ∀ s t u C,C∈base s t → good s t u C=true → (mark s t u C).elim
      (fun e=>e.val∈samplingAvailableMarkSideLeft ed (priceHigh h τ s) (priceHigh h τ u) (qualify s u))
      (fun f=>f.val∈samplingAvailableMarkSideLeft ed (priceHigh h τ t) (priceHigh h τ u) (qualify t u))) :
    c*independentMean p (fun s t=>((base s t).card:ℝ)) ≤ 
      2*independentMean p (fun s t=>∑ C∈qualify s t,((actualComponentVertices ed
        (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)) := by
  let A (s t : Finset E) : Finset E :=
    samplingAvailableMarkSideLeft ed (priceHigh h τ s) (priceHigh h τ t) (qualify s t)
  let Q (s t : Finset E) : ℝ := ∑ C∈qualify s t, (actualComponentVertices ed
    (priceHigh h τ s) (priceHigh h τ t) C).card
  have hM (s t u : Finset E) :
      (((base s t).filter (fun C=> good s t u C=true)).card:ℝ) ≤ ((A s u).card:ℝ)+(A t u).card := by
    exact_mod_cast actual_sampled_marks_have_no_collisions ed _ _
      ((base s t).filter (fun C=>good s t u C=true)) (A s u) (A t u) (mark s t u)
      (fun C H=>hOwn s t u C (Finset.mem_filter.mp H).1 (Finset.mem_filter.mp H).2)
      (fun C H=>hAv s t u C (Finset.mem_filter.mp H).1 (Finset.mem_filter.mp H).2)
  have hBase := independent_third_sample_dependent_accounting (highComponentType ed h τ)
    p hp hP base good (fun s t=>((A s t).card:ℝ)) (fun s t=>((A s t).card:ℝ)) c hGood hM
  have hA (s t : Finset E) : ((A s t).card:ℝ) ≤ Q s t := by
    have H := sampling_available_sides_card_eq ed (priceHigh h τ s) (priceHigh h τ t) (qualify s t)
    have H' := congrArg (fun n : ℕ => (n:ℝ)) H
    push_cast at H'
    have hNN : (0:ℝ) ≤ (samplingAvailableMarkSideRight ed (priceHigh h τ s) (priceHigh h τ t) (qualify s t)).card :=
      Nat.cast_nonneg _
    change ((A s t).card:ℝ)+_ = Q s t at H'
    linarith only [H',hNN]
  have hBB : independentMean p (fun s t=>((A s t).card:ℝ)) ≤ independentMean p Q := by
    unfold independentMean
    exact Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun t _=>
      mul_le_mul_of_nonneg_left (hA s t) (mul_nonneg (hp s) (hp t))))
  change _ ≤ 2*independentMean p Q
  linarith only [hBase,hBB]

theorem stronger_sampling_stability_from_loose_mark_counts
    (M A L P P₀ B B₆ J D₀ D₁ n ρ O C Z : ℝ)
    (hA : 0 ≤ A) (hPP : 0 ≤ P+P₀) (hJ : 0 ≤ J) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hL0 : 0 ≤ L) (hn : 1 ≤ n) (hρ : 0 ≤ ρ)
    (hB : B/42 ≤ 6*(P+P₀)+4*J+4*D₀+12*D₁)
    (hB₆ : B₆/3 ≤ 6*(P+P₀)+8*B+4*D₀+12*D₁)
    (hL : L ≤ P+P₀+2*B+4*B₆+12*D₁) (hLM : M/2 ≤ L)
    (hD : D₀ ≤ 2*A/samplingSigma+4*n*ρ)
    (hBd : D₁ ≤ 7000*samplingSigma*L) (hO : O ≤ 100*n^2*ρ)
    (hMargin : (P+P₀)/20000+J/16-2*D₀-2*D₁-O ≤ Z-C)
    (hLower : Z ≤ C+2*(26+2/3)*A/samplingSigma) :
    M ≤ samplingK*(A+n^2*ρ) := by
  have Hcount : L ≤ 24769*(P+P₀)+16464*J+16512*D₀+49548*D₁ := by
    linarith only [hB,hB₆,hL]
  have Hpre : L/500000000-3*D₀-3*D₁-O ≤ Z-C := by
    linarith only [Hcount,hMargin,hPP,hJ,hD₀,hD₁]
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have Hn : n ≤ n^2 := by nlinarith only [mul_le_mul_of_nonneg_left hn hn0]
  have Hnρ := mul_le_mul_of_nonneg_right Hn hρ
  have HR : 0 ≤ n^2*ρ := mul_nonneg (sq_nonneg n) hρ
  have H : (1/10^10)*M ≤ 10^20*A+10^5*n^2*ρ := by
    norm_num [samplingSigma] at hD hBd hLower ⊢
    linarith only [hA,hL0,hLM,hD,hBd,hO,Hpre,hLower,Hnρ,HR]
  norm_num [samplingK] at ⊢
  norm_num at H
  linarith only [H,HR,hA]

#print axioms actual_sampling_mark_transfer
#print axioms stronger_sampling_stability_from_loose_mark_counts
end
end FKS
