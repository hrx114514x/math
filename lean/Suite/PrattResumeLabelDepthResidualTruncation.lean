import Suite.PrattResumeLabelDepthSmoothLipschitz
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

/-- The unobserved contribution from a heavy child can occur only when
the observed sample leaves at least that much total residual mass. This
avoids a separate probabilistic hitting calculation. -/
theorem pratt_label_finite_recursion_residual_truncation {α : Type*} [DecidableEq α]
    (Q R : Finset α) (hR : R⊆Q) (w g : α→ℝ)
    (hw : ∀ q∈Q,0≤w q) (hQ : ∑ q∈Q,w q≤1)
    (δ : ℝ) (hδ : 0<δ) (F : PrattBoundedSmoothTest)
    (C : ℝ) (hC : ∀ x,|F.f x|≤C) :
    let full := 1+∑ q∈Q,w q*g q
    let part := 1+∑ q∈R,w q*g q
    let small := ∑ q∈Q.filter (fun q=>w q≤δ),w q*|g q|
    let res := 1-∑ q∈R,w q
    |F.f full-F.f part|≤(2*C+1)*small+2*C*(res/δ) := by
  dsimp only
  let V := ∑ q∈Q.filter (fun q=>w q≤δ),w q*|g q|
  let r := 1-∑ q∈R,w q
  have hC0 : 0≤C := (abs_nonneg _).trans (hC 0)
  have hK : 0≤2*C+1 := by positivity
  have hn : 0≤V := Finset.sum_nonneg (fun q hq=>mul_nonneg (hw q (Finset.mem_filter.mp hq).1) (abs_nonneg _))
  have hrest : (∑ q∈Q \ R,w q)≤r := by
    have he := Finset.sum_sdiff hR (f:=w)
    unfold r
    linarith only [he,hQ]
  have hr : 0≤r := (Finset.sum_nonneg (fun q hq=>hw q (Finset.mem_sdiff.mp hq).1)).trans hrest
  by_cases hh : δ≤r
  · have hA := (abs_sub _ _).trans (add_le_add (hC (1+∑ q∈Q,w q*g q))
      (hC (1+∑ q∈R,w q*g q)))
    have h1 : 1≤r/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hh)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2*C by positivity)
    change _≤(2*C+1)*V+2*C*(r/δ)
    linarith only [hA,h2,mul_nonneg hK hn]
  · have hS : Q \ R⊆Q.filter (fun q=>w q≤δ) := by
      intro q hq
      have h := (Finset.single_le_sum (fun x hx=>hw x (Finset.mem_sdiff.mp hx).1) hq).trans hrest
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,h.trans (le_of_not_ge hh)⟩
    have hGap :
        |(1+∑ q∈Q,w q*g q)-(1+∑ q∈R,w q*g q)|≤V := by
      have he := Finset.sum_sdiff hR (f:=fun q=>w q*g q)
      rw [show (1+∑ q∈Q,w q*g q)-(1+∑ q∈R,w q*g q)=
          ∑ q∈Q \ R,w q*g q by linarith only [he]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have he' : (∑ q∈Q \ R,|w q*g q|)=∑ q∈Q \ R,w q*|g q| :=
        Finset.sum_congr rfl (fun q hq=>by rw [abs_mul,abs_of_nonneg (hw q (Finset.mem_sdiff.mp hq).1)])
      rw [he']
      exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun q hq _=>
        mul_nonneg (hw q (Finset.mem_filter.mp hq).1) (abs_nonneg _))
    exact ((F.global_lipschitz_bound C hC _ _).trans (mul_le_mul_of_nonneg_left hGap hK)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (div_nonneg hr hδ.le)))

#print axioms pratt_label_finite_recursion_residual_truncation
end
end Pratt
