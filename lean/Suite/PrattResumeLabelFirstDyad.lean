import Suite.PrattResumeLabelFirstSmallChild
import Suite.PrattResumeLabelFirstLargeChild
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open scoped BigOperators Classical
open Filter
noncomputable section
set_option maxHeartbeats 3200000

/-- Untruncated actual prime-child first moment on each exact dyad.
The model still has the manuscript's D_X cutoff. -/
theorem pratt_label_first_moment_dyad (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
    ∀ f : ℕ→ℝ, (∀ q,q.Prime → |f q|≤Real.log (q:ℝ)) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ q∈((p-1).divisors.filter Nat.Prime),f q)-
       ((X:ℝ)/U)*(∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1))|≤
        K*(X:ℝ)*U^(-a) := by
  let b := (a+1/2)/2
  have hab : a<b := by dsimp [b]; linarith
  have hb : 0<b := ha.trans hab
  have hb' : b<1/2 := by dsimp [b]; linarith
  let δ := b-a
  have hδ : 0<δ := sub_pos.mpr hab
  obtain ⟨K₁,hK₁,HK₁⟩:=pratt_label_first_moment_small_child H b a hb hb' ha
  obtain ⟨K₂,hK₂,HK₂⟩:=pratt_label_first_moment_large_child
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Hpow := (isLittleO_log_rpow_atTop (r:=δ) hδ).bound (by norm_num : (0:ℝ)<1)
  refine ⟨3*K₁+K₂,by positivity,?_⟩
  filter_upwards [HK₁,hLog.eventually Hpow,hLog.eventually (eventually_ge_atTop (256:ℝ))]
    with X HX hNum hU
  dsimp only
  intro f hf
  let U := Real.log (X:ℝ)
  change 256≤U at hU
  have hUp : 0<U := by linarith
  have hU₁ : 1≤U := by linarith
  have hPower : 1≤U^δ := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hU₁ hδ.le
  change ‖Real.log U‖≤1*‖U^δ‖ at hNum
  rw [Real.norm_of_nonneg (Real.log_nonneg hU₁),Real.norm_of_nonneg (Real.rpow_nonneg hUp.le _),one_mul] at hNum
  have hShift : U^(-b)*(1+Real.log U)≤2*U^(-a) := by
    have hS : 1+Real.log U≤2*U^δ := by linarith
    have h := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hUp.le (-b))
    refine h.trans_eq ?_
    rw [show U^(-b)*(2*U^δ)=2*(U^(-b)*U^δ) by ring,←Real.rpow_add hUp]
    congr 2
    unfold δ
    ring
  have hInv : 1/Real.sqrt U≤U^(-a) := by
    rw [Real.sqrt_eq_rpow,one_div,←Real.rpow_neg hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU₁ (by linarith)
  let D := prattLabelSourceCutoff X
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let S := ∑ p∈P,∑ q∈((p-1).divisors.filter Nat.Prime),f q
  let S₁ := ∑ p∈P,∑ q∈((p-1).divisors.filter (fun q=>q∈D ∧ q.Prime)),f q
  let S₂ := ∑ p∈P,∑ q∈((p-1).divisors.filter (fun q=>q∉D ∧ q.Prime)),f q
  let E := ((X:ℝ)/U)*(∑ q∈D.filter Nat.Prime,f q/((q:ℝ)-1))
  have hSS : S=S₁+S₂ := by
    unfold S S₁ S₂
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.sum_filter_add_sum_filter_not ((p-1).divisors.filter Nat.Prime) (fun q=>q∈D) f
    rw [Finset.filter_filter,Finset.filter_filter] at h
    simpa only [and_comm] using h.symm
  have h1 : |S₁-E|≤K₁*((X:ℝ)*U^(-a)+(X:ℝ)*U^(-b)*(1+Real.log U)) := HX f hf
  have h2 : |S₂|≤K₂*(X:ℝ)/Real.sqrt U := HK₂ X hU f hf
  change |S-E|≤(3*K₁+K₂)*(X:ℝ)*U^(-a)
  rw [show S-E=(S₁-E)+S₂ by linarith only [hSS]]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  calc
    _ = K₁*((X:ℝ)*U^(-a)+(X:ℝ)*(U^(-b)*(1+Real.log U)))+
      (K₂*(X:ℝ))*(1/Real.sqrt U) := by ring
    _ ≤ K₁*((X:ℝ)*U^(-a)+(X:ℝ)*(2*U^(-a)))+(K₂*(X:ℝ))*U^(-a) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hShift (Nat.cast_nonneg X)) _) hK₁.le)
        (mul_le_mul_of_nonneg_left hInv (by positivity))
    _ = _ := by ring

#print axioms pratt_label_first_moment_dyad
end
end Pratt
