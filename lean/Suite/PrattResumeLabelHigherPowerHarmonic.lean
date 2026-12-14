import Suite.PrattResumeLabelVonMangoldtFactorial
import Suite.PrattResumeLabelPrimeGeometric
import Mathlib.Analysis.PSeries

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelHigherPowerConstant : ℝ := 8*(∑' p : ℕ,1/(p:ℝ)^(3/2:ℝ))

/-- Uniform, actual harmonic Λ mass at non-prime prime powers. -/
theorem pratt_label_higher_power_harmonic (N : ℕ) :
    (∑ n∈(Finset.Icc 1 N).filter (fun n=>¬n.Prime),prattLabelVonMangoldt n/(n:ℝ))≤
      prattLabelHigherPowerConstant := by
  classical
  let P := (Finset.Icc 1 N).filter (fun p=>p.Prime)
  let E := Finset.Icc 2 N
  let S := (Finset.Icc 1 N).filter (fun n=>¬n.Prime)
  let F (n : ℕ) := prattLabelVonMangoldt n/(n:ℝ)
  let g (z : ℕ×ℕ) := z.1^z.2
  have hF (n : ℕ) : 0≤F n := by
    unfold F
    rw [pratt_label_von_mangoldt_exact]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have HS : S.filter IsPrimePow⊆(P×ˢE).image g := by
    intro n hn
    obtain ⟨hs,hnP⟩:=Finset.mem_filter.mp hn
    obtain ⟨hI,hnNP⟩:=Finset.mem_filter.mp hs
    obtain ⟨p,hpn,k,hkn,hp,hk,hN⟩:=(isPrimePow_nat_iff_bounded n).mp hnP
    have hK : 2≤k := by
      by_contra! H
      have HH : k=1 := by omega
      rw [HH,pow_one] at hN
      exact hnNP (hN ▸ hp)
    have hNup := (Finset.mem_Icc.mp hI).2
    exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hpn.trans hNup⟩,hp⟩,
        Finset.mem_Icc.mpr ⟨hK,hkn.trans hNup⟩⟩,hN⟩
  have hE : (∑ n∈S,F n)=∑ n∈S.filter IsPrimePow,F n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    have H : ¬IsPrimePow n := fun h=>hn' (Finset.mem_filter.mpr ⟨hn,h⟩)
    unfold F prattLabelVonMangoldt
    rw [if_neg H,zero_div]
  have hGeom (p : ℕ) (hp : p∈P) : (∑ k∈E,F (p^k))≤8*(1/(p:ℝ)^(3/2:ℝ)) := by
    have hpP := (Finset.mem_filter.mp hp).2
    have hp₀ : 0<(p:ℝ) := by exact_mod_cast hpP.pos
    have hp₁ : 1≤(p:ℝ) := by exact_mod_cast hpP.one_lt.le
    have hL : 0≤Real.log (p:ℝ) := Real.log_nonneg hp₁
    have hG : (∑ k∈E,F (p^k))=
        Real.log (p:ℝ)*(∑ k∈E,1/(p:ℝ)^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk₀ : k≠0 := by have H := (Finset.mem_Icc.mp hk).1; omega
      unfold F
      rw [pratt_label_von_mangoldt_exact,ArithmeticFunction.vonMangoldt_apply_pow hk₀,
        ArithmeticFunction.vonMangoldt_apply_prime hpP,Nat.cast_pow]
      ring
    have hUp : Real.log (p:ℝ)≤2*(p:ℝ)^(1/2:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp₀ (1/2:ℝ))
      rw [Real.log_rpow hp₀] at H
      linarith
    rw [hG]
    calc
      _ ≤ Real.log (p:ℝ)*(4/(p:ℝ)^2) := mul_le_mul_of_nonneg_left
        (pratt_repeated_prime_single_geometric p hpP.two_le E (fun _ hk=>(Finset.mem_Icc.mp hk).1)) hL
      _ ≤ (2*(p:ℝ)^(1/2:ℝ))*(4/(p:ℝ)^2) := mul_le_mul_of_nonneg_right hUp (by positivity)
      _ = _ := by
        rw [show (2*(p:ℝ)^(1/2:ℝ))*(4/(p:ℝ)^2)=8*((p:ℝ)^(1/2:ℝ)/(p:ℝ)^2) by ring]
        rw [←Real.rpow_natCast (p:ℝ) 2,←Real.rpow_sub hp₀]
        norm_num only [Nat.cast_ofNat]
        rw [Real.rpow_neg hp₀.le,one_div]
  change (∑ n∈S,F n)≤_
  rw [hE]
  refine ((Finset.sum_le_sum_of_subset_of_nonneg HS (fun n _ _=>hF n)).trans
    (Finset.sum_image_le_of_nonneg (fun z _=>hF z))).trans ?_
  rw [Finset.sum_product (f:=fun z : ℕ×ℕ=>F (g z))]
  have HH := (Finset.sum_le_sum (s:=P) hGeom)
  refine HH.trans ?_
  rw [←Finset.mul_sum]
  have Hsumm : Summable (fun p : ℕ=>1/(p:ℝ)^(3/2:ℝ)) := by
    simp only [one_div]
    exact Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact mul_le_mul_of_nonneg_left (Hsumm.sum_le_tsum _ (fun _ _=>by positivity)) (by norm_num)

#print axioms pratt_label_higher_power_harmonic
end
end Pratt
