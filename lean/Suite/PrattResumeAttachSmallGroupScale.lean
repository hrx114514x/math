import Suite.PrattResumeAttachExactGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
noncomputable section

/-- A first group of the manuscript's size is small enough even after k
    deletions, simultaneously for all relevant word lengths j. -/
theorem pratt_attach_small_groups_eventual (b : ℝ) (hb : 2≤b) :
    ∀ᶠ L : ℝ in atTop, ∀ (j k : ℕ) (c : ℝ),
      ((j+1:ℕ):ℝ)≤13*Real.log L → (k:ℝ)≤L → 0≤c →
      c≤2*L^(1/4-b:ℝ) → (k:ℝ)*c≤1/(512*((j+1:ℕ):ℝ)^2) := by
  let δ := (1:ℝ)/(1024*169)
  have hδ : 0<δ := by unfold δ; norm_num
  have H := (isLittleO_log_rpow_rpow_atTop (s:=3/4) 2 (by norm_num)).bound hδ
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L hL hL₁
  intro j k c hj hk hc hC
  let U := Real.log L
  have hU : 0≤U := Real.log_nonneg hL₁
  have hLp : 0<L := by linarith only [hL₁]
  have hUβ : U^2≤δ*L^(3/4:ℝ) := by
    change ‖U^(2:ℝ)‖ ≤ δ*‖L^(3/4:ℝ)‖ at hL
    rw [show U^(2:ℝ)=U^2 from Real.rpow_natCast U 2] at hL
    have H₁ : 0≤U^2 := sq_nonneg _
    have H₂ : 0≤L^(3/4:ℝ) := Real.rpow_nonneg hLp.le _
    simpa only [Real.norm_of_nonneg H₁,Real.norm_of_nonneg H₂] using hL
  have hA : (k:ℝ)*c≤2*L^(-3/4:ℝ) := by
    calc
      _ ≤ L*(2*L^(1/4-b:ℝ)) := mul_le_mul hk hC hc hLp.le
      _ = 2*(L^(1:ℝ)*L^(1/4-b:ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2*L^(5/4-b:ℝ) := by
        rw [←Real.rpow_add hLp,show (1:ℝ)+(1/4-b)=5/4-b by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hb])) (by norm_num)
  have hK : ((j+1:ℕ):ℝ)^2≤169*U^2 := by
    have H := pow_le_pow_left₀ (by positivity : 0≤((j+1:ℕ):ℝ)) hj 2
    exact H.trans_eq (by change (13*U)^2=_; ring)
  apply (le_div_iff₀ (by positivity : 0<512*((j+1:ℕ):ℝ)^2)).mpr
  calc
    _ ≤ (2*L^(-3/4:ℝ))*(512*(169*U^2)) := mul_le_mul hA
      (mul_le_mul_of_nonneg_left hK (by norm_num))
      (by positivity : 0≤512*((j+1:ℕ):ℝ)^2) (by positivity : 0≤2*L^(-3/4:ℝ))
    _ = (1024*169)*L^(-3/4:ℝ)*U^2 := by ring
    _ ≤ (1024*169)*L^(-3/4:ℝ)*(δ*L^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_left hUβ (by positivity)
    _ = 1 := by
      unfold δ
      rw [show (1024*169:ℝ)*L^(-3/4:ℝ)*(1/(1024*169)*L^(3/4:ℝ))=
        L^(-3/4:ℝ)*L^(3/4:ℝ) by ring,
        ←Real.rpow_add hLp,show (-3/4:ℝ)+3/4=0 by norm_num,Real.rpow_zero]

#print axioms pratt_attach_small_groups_eventual
end
end Pratt
