import Suite.PPTV23ReversibleLeavesBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanSuite.PPTSlot
open Filter
open scoped BigOperators Topology
noncomputable section

def leafRate (K : ℕ) : ℝ := 2/(K:ℝ)^5

def sourceShortExcursionFactor (K l : ℕ) : ℝ :=
  (2*(K:ℝ)*leafRate K)*
    ∫ τ in (1/4:ℝ)..(1/3:ℝ),leafExcursionShort K (leafRate K) l τ

theorem short_excursion_growth_uniform :
    ∃ c : ℝ, 0<c ∧ ∀ K l : ℕ, 0<K → l<K →
    c*(K:ℝ) ≤ sourceShortExcursionFactor K l := by
  let c := Real.exp (-(2:ℝ)/3)/(3*8^6*(Nat.factorial 6:ℝ))
  refine ⟨c,by dsimp [c]; positivity,fun K l Kp ll => ?_⟩
  have KpR : (0:ℝ)<K := by exact_mod_cast Kp
  have K1 : (1:ℝ)≤K := by exact_mod_cast Kp
  have mu0 : 0≤leafRate K := by unfold leafRate; positivity
  have muU : leafRate K≤2 := by
    unfold leafRate
    apply (div_le_iff₀ (pow_pos KpR _)).mpr
    have hh := one_le_pow₀ K1 (n:=5)
    linarith
  have lower := leaf_short_uniform_integral K l (leafRate K) Kp ll mu0
  have exp1 : Real.exp (-(2:ℝ)/3)*Real.exp ((K:ℝ)/8) ≤ Real.exp ((K:ℝ)/8-leafRate K/3) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have exp2 : ((K:ℝ)/8)^6/(Nat.factorial 6:ℝ)≤Real.exp ((K:ℝ)/8) := by
    rw [real_exp_series]
    exact (NormedSpace.expSeries_div_summable ℝ _).le_tsum _ (fun _ _ => by positivity)
  calc
    _ = (2*(K:ℝ)*leafRate K) * ((1:ℝ)/12*
        ((Real.exp (-(2:ℝ)/3)*(((K:ℝ)/8)^6/(Nat.factorial 6:ℝ)))/(K:ℝ))) := by
      dsimp [c,leafRate]
      field_simp
      ring
    _ ≤ (2*(K:ℝ)*leafRate K)*((1:ℝ)/12*(Real.exp ((K:ℝ)/8-leafRate K/3)/(K:ℝ))) := by
      repeat apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ KpR.le
      exact (mul_le_mul_of_nonneg_left exp2 (Real.exp_nonneg _)).trans exp1
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

theorem every_fixed_short_threshold (b : ℝ) :
    ∃ K0 : ℕ, ∀ K l : ℕ, K0≤K → 0<K → l<K → b<sourceShortExcursionFactor K l := by
  obtain ⟨c,c0,h⟩ := short_excursion_growth_uniform
  obtain ⟨K0,k0⟩ := exists_nat_gt (b/c)
  refine ⟨K0,fun K l HK KP hl => ?_⟩
  have r : b/c<(K:ℝ) := k0.trans_le (by exact_mod_cast HK)
  exact (by have z := (div_lt_iff₀ c0).mp r; linarith : b<c*(K:ℝ)).trans_le (h K l KP hl)

theorem reversible_long_excursions_sum_bound (v : ℝ) (v0 : 0≤v) :
    (∑' j : ℕ,v^(j+1)/(((j+1).factorial:ℝ)^2)) ≤ Real.exp v-1 := by
  let a (j : ℕ) := v^(j+1)/(((j+1).factorial:ℝ)^2)
  let b (j : ℕ) := v^(j+1)/((j+1).factorial:ℝ)
  have bS : Summable b := (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable ℝ v)
  have ab (j) : a j≤b j := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have fp : (1:ℝ)≤((j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr fp) (show 0<((j+1).factorial:ℝ) by positivity).le]
  have aS := Summable.of_nonneg_of_le (fun j => by dsimp [a]; positivity) ab bS
  apply (aS.tsum_le_tsum ab bS).trans
  have e := (NormedSpace.expSeries_div_summable ℝ v).tsum_eq_zero_add
  change (∑' j : ℕ,v^j/(j.factorial:ℝ))=v^0/(((0:ℕ).factorial):ℝ)+(∑' j,b j) at e
  rw [← real_exp_series] at e
  norm_num at e
  linarith

#print axioms every_fixed_short_threshold
#print axioms reversible_long_excursions_sum_bound
end
end LeanSuite.PPTSlot
