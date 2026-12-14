import Suite.PrattResumeAttachHugeAssembly
import Suite.PrattResumeAttachHugeTail

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

private theorem pratt_eventually_logpow_ratio (n : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ v : ℝ in atTop, (Real.log v)^n/v≤δ := by
  have H := (isLittleO_log_rpow_rpow_atTop (s:=1) (n:ℝ) (by norm_num)).bound hδ
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with v hv hv₁
  have hLog := Real.log_nonneg hv₁
  have hvp : 0<v := by linarith
  rw [Real.rpow_one,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hLog _),
    Real.norm_of_nonneg hvp.le] at hv
  exact (div_le_iff₀ hvp).mpr hv

/-- Very-large first multipliers contribute o(1), uniformly over the
    actual starting prime and all permitted finite dyads and words, under
    the manuscript's three deterministic window bounds.
    The sum already includes all genuine prime tests on the path labels. -/
theorem pratt_attach_very_large (a b c τ ε : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hτ : 0≤τ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ (q : ℕ) (hq : 2≤q) (D : Finset ℕ)
      (J H : ℕ→Finset ℕ),
      (∀ i∈D,N ≤ i) →
      (∀ i∈D,(q:ℝ)≤Real.exp (a*((i:ℝ)*Real.log 2)^2)) →
      (∀ i∈D,∀ j∈J i,1 ≤ j ∧ ((j+1:ℕ):ℝ)≤c*Real.log ((i:ℝ)*Real.log 2)) →
      (∀ i∈D,∀ m∈H i,2≤m ∧ (m:ℝ)≤Real.exp (b*Real.log ((i:ℝ)*Real.log 2))) →
      ∑ i∈D,∑ j∈J i,∑ f : Fin j → {m // m∈H i},
        (∏ z,τ/((f z).val:ℝ))*prattAttachmentHugeWordMass (2^i) q (prattAttachmentWord f) < ε := by
  classical
  let C := 1+10000*Real.exp 12*c+τ*(1+b)
  have hCp : 0<C := by unfold C; positivity
  have hCS : 0<100000*(c+1) := by positivity
  have hC₁ : 10000*Real.exp 12*c≤C := by unfold C; nlinarith only [hτ,hb,mul_nonneg hτ hb]
  have hC₂ : τ*(1+b)≤C := by
    unfold C; have H : 0≤10000*Real.exp 12*c := by positivity
    linarith only [H]
  obtain ⟨N₁,hN₁⟩ := pratt_attach_huge_log_tail _ (div_pos hε (show 0<4*C^3 by positivity))
  let v (i : ℕ) := (i:ℝ)*Real.log 2
  have hv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hv.eventually (pratt_eventually_logpow_ratio 2 _ (one_div_pos.mpr hCS)))
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (hv.eventually (pratt_eventually_logpow_ratio 3 ((1/2:ℝ)/C^2)
    (div_pos (by norm_num) (pow_pos hCp 2))))
  let T := max (Real.exp 1) (max (a+b*c) (10000+Real.exp 2))
  obtain ⟨N₄,hN₄⟩ := eventually_atTop.mp (hv.eventually (eventually_ge_atTop T))
  let N := max (max N₁ N₂) (max N₃ N₄)
  refine ⟨N,fun q hq D J H hD hQ hJ hH=>?_⟩
  have hD₁ (i : ℕ) (hi : i∈D) : N₁ ≤ i := (le_max_left _ _).trans ((le_max_left _ _).trans (hD i hi))
  have hTail := hN₁ D hD₁
  have bound (i : ℕ) (hi : i∈D) :
      ∑ j∈J i,∑ f : Fin j → {m // m∈H i},
        (∏ z,τ/((f z).val:ℝ))*prattAttachmentHugeWordMass (2^i) q (prattAttachmentWord f)
        ≤ 4*C^3*(Real.log (v i))^5/(v i)^2 := by
    have hiN := hD i hi
    have hi₂ : N₂ ≤ i := (le_max_right _ _).trans ((le_max_left _ _).trans hiN)
    have hi₃ : N₃ ≤ i := (le_max_left _ _).trans ((le_max_right _ _).trans hiN)
    have hi₄ : N₄ ≤ i := (le_max_right _ _).trans ((le_max_right _ _).trans hiN)
    have hvL : Real.exp 1≤v i := (le_max_left _ _).trans (hN₄ _ hi₄)
    have hvp : 0<v i := (Real.exp_pos _).trans_le hvL
    have hCoeff : a+b*c≤v i := (le_max_left _ _).trans ((le_max_right _ _).trans (hN₄ _ hi₄))
    have hM' : 10000+Real.exp 2≤v i := (le_max_right _ _).trans ((le_max_right _ _).trans (hN₄ _ hi₄))
    have hLog : Real.log (((2:ℕ)^i:ℕ):ℝ)=v i := by
      rw [Nat.cast_pow,Nat.cast_two,Real.log_pow]
    have hM : Real.exp (10000+Real.exp 2)≤(((2:ℕ)^i:ℕ):ℝ) := by
      have H := Real.exp_le_exp.mpr hM'
      rw [← hLog,Real.exp_log (by positivity)] at H
      exact H
    have hSieve : 100000*c*(Real.log (v i))^2≤v i := by
      have H := (div_le_iff₀ hvp).mp (hN₂ _ hi₂)
      have H' := (le_div_iff₀ hCS).mp
        (show (Real.log (v i))^2 ≤ (v i)/(100000*(c+1)) by
          convert H using 1 <;> ring)
      nlinarith only [H',sq_nonneg (Real.log (v i))]
    have hSmall : C^2*(Real.log (v i))^3/v i≤1/2 := by
      have H := mul_le_mul_of_nonneg_left (hN₃ _ hi₃) (pow_nonneg hCp.le 2)
      calc
        _ = C^2*((Real.log (v i))^3/v i) := by ring
        _ ≤ _ := H
        _ = 1/2 := by field_simp [hCp.ne'] <;> ring
    have Hbound := pratt_attach_huge_actual_dyad (2^i) q a b c C τ (J i) (H i) hq hτ ha hb hc hM
      (hLog ▸ hvL) (hLog ▸ hQ i hi)
      (fun j hj=>hLog ▸ hJ i hi j hj) (fun m hm=>hLog ▸ hH i hi m hm)
      (hLog ▸ hCoeff) hC₁ hC₂ (hLog ▸ hSieve) (hLog ▸ hSmall)
    rw [hLog] at Hbound
    exact Hbound
  calc
    _ ≤ ∑ i∈D,4*C^3*(Real.log (v i))^5/(v i)^2 := Finset.sum_le_sum bound
    _ = (4*C^3)*(∑ i∈D,(Real.log (v i))^5/(v i)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ < ε := (lt_div_iff₀' (show 0<4*C^3 by positivity)).mp hTail

#print axioms pratt_attach_very_large
end
end Pratt
