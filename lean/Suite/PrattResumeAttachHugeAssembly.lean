import Suite.PrattResumeAttachHugeCoefficients
import Suite.PrattResumeAttachHarmonic
import Suite.PrattResumeAttachHugeDyad
import Suite.PrattResumeAttachHugeMass

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

/-- The manuscript's very-large first-multiplier bound on every finite
    dyad. The hypotheses are the literal deterministic logarithmic
    windows for root size, path length and each tiny multiplier. -/
theorem pratt_attach_huge_actual_dyad (M q : ℕ) (a b c C τ : ℝ)
    (J H : Finset ℕ) (hq : 2≤q) (hτ : 0≤τ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hM : Real.exp (10000+Real.exp 2)≤(M:ℝ))
    (hV : Real.exp 1≤Real.log (M:ℝ))
    (hQ : (q:ℝ)≤Real.exp (a*(Real.log (M:ℝ))^2))
    (hJ : ∀ j∈J,1 ≤ j ∧ ((j+1:ℕ):ℝ)≤c*Real.log (Real.log (M:ℝ)))
    (hH : ∀ m∈H,2≤m ∧ (m:ℝ)≤Real.exp (b*Real.log (Real.log (M:ℝ))))
    (hCoeff : a+b*c≤Real.log (M:ℝ))
    (hC₁ : 10000*Real.exp 12*c≤C) (hC₂ : τ*(1+b)≤C)
    (hSieve : 100000*c*(Real.log (Real.log (M:ℝ)))^2≤Real.log (M:ℝ))
    (hSmall : C^2*(Real.log (Real.log (M:ℝ)))^3/Real.log (M:ℝ)≤1/2) :
    ∑ j∈J,∑ f : Fin j → {m // m∈H},
      (∏ i,τ/((f i).val:ℝ))*prattAttachmentHugeWordMass M q (prattAttachmentWord f)
      ≤ 4*C^3*(Real.log (Real.log (M:ℝ)))^5/(Real.log (M:ℝ))^2 := by
  classical
  let v := Real.log (M:ℝ)
  let u := Real.log v
  have hvp : 0<v := (Real.exp_pos _).trans_le hV
  have hu : 1≤u := by
    unfold u
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hV
  have hv : 1≤v := (Real.one_le_exp (by norm_num)).trans hV
  have hUV : u≤v := (Real.log_le_sub_one_of_pos hvp).trans (sub_le_self _ zero_le_one)
  have hC : 0≤C := hC₁.trans' (by positivity)
  let D := ⌊Real.exp (b*u)⌋₊
  have hDp : 1≤D := Nat.le_floor ((by norm_num : (1:ℕ)=(1:ℕ)) ▸
    (show ((1:ℕ):ℝ)≤Real.exp (b*u) by norm_cast at *; exact Real.one_le_exp (by positivity)))
  have hD : (D:ℝ)≤Real.exp (b*u) := Nat.floor_le (Real.exp_pos _).le
  have hDlog : Real.log (D:ℝ)≤b*u := by
    rw [← Real.log_exp (b*u)]
    exact Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hDp) hD
  have hHsum : (∑ m∈H,τ/(m:ℝ))≤C*u := by
    have HS := pratt_harmonic_multipliers_le_log H D τ hτ
      (fun m hm=>⟨Nat.zero_lt_of_lt (hH m hm).1,Nat.le_floor (hH m hm).2⟩)
    have H₁ : 1+Real.log (D:ℝ)≤(1+b)*u := by
      nlinarith only [hDlog,hu]
    exact HS.trans ((mul_le_mul_of_nonneg_left H₁ hτ).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hC₂ (by linarith)))
  let W (j : ℕ) := ∑ f : Fin j → {m // m∈H},
    (∏ i,τ/((f i).val:ℝ))*prattAttachmentHugeWordMass M q (prattAttachmentWord f)
  have hW (j : ℕ) (hj : j∈J) :
      W j/2≤(C*u^2/v)^(j+1)*(C*u)^j := by
    have hju : (j:ℝ)≤c*u := by have HS := (hJ j hj).2; push_cast at HS; linarith only [HS]
    have hS : 100000*((j+1:ℕ):ℝ)*u≤v := by
      have HS : 100000*((j+1:ℕ):ℝ)*u≤100000*c*u^2 := by
        have H' := mul_le_mul_of_nonneg_right (hJ j hj).2 (show 0≤100000*u by positivity)
        nlinarith only [H']
      exact HS.trans hSieve
    have hA : (10000*Real.exp 12*((j+1:ℕ):ℝ)*u)/v≤C*u^2/v := by
      apply div_le_div_of_nonneg_right _ hvp.le
      have H' := mul_le_mul_of_nonneg_left (hJ j hj).2 (show 0≤10000*Real.exp 12*u by positivity)
      have HH := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg u)
      nlinarith only [H',HH]
    have HCO (f : Fin j → {m // m∈H}) (i : Fin j.succ) := pratt_attach_huge_coefficients
      q (prattAttachmentWord f) v a b c hvp.le ha hb hc hq hQ
      (fun m hm=>by
        unfold prattAttachmentWord at hm
        obtain ⟨z,rfl⟩:=List.mem_ofFn.mp hm
        have H' := hH _ (f z).prop
        exact ⟨H'.1,H'.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hUV hb))⟩)
      (by simp [prattAttachmentWord]; exact hju.trans (mul_le_mul_of_nonneg_left hUV hc))
      hCoeff i
    have Hmass := pratt_attach_huge_word_mass M q j H τ (Nat.zero_lt_of_lt hq) hτ
      (fun m hm=>Nat.zero_lt_of_lt (hH m hm).1) hM hS HCO
    dsimp only at Hmass
    change W j≤2*((10000*Real.exp 12*((j+1:ℕ):ℝ)*u)/v)^(j+1)*(∑ m∈H,τ/(m:ℝ))^j at Hmass
    have HH := mul_le_mul
      (pow_le_pow_left₀ (show 0≤(10000*Real.exp 12*((j+1:ℕ):ℝ)*u)/v by positivity) hA (j+1))
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun m _=>div_nonneg hτ (by positivity))) hHsum j)
      (by positivity) (by positivity)
    linarith only [HH,Hmass]
  have HFinal := pratt_huge_dyad_geometric v C hv hC hSmall J (fun j hj=>(hJ j hj).1)
    (fun j=>W j/2) hW
  change (∑ j∈J,W j) ≤ _
  rw [← Finset.sum_div] at HFinal
  change (∑ j∈J,W j) ≤ 4*C^3*u^5/v^2
  change (∑ j∈J,W j)/2 ≤ 2*C^3*u^5/v^2 at HFinal
  calc
    _ ≤ (2*C^3*u^5/v^2)*2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp HFinal
    _ = _ := by ring

#print axioms pratt_attach_huge_actual_dyad
end
end Pratt
