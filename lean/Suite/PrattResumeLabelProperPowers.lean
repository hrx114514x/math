import Suite.PrattResumeLabelDivisorCube
import Mathlib.NumberTheory.VonMangoldt

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelProperPowers (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n=>IsPrimePow n ∧ ¬n.Prime)

def prattLabelProperPowersShift (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun h=>h+1∈prattLabelProperPowers N)

theorem pratt_label_proper_power_count (N : ℕ) :
    (prattLabelProperPowers N).card≤N.sqrt*N.log2 := by
  let P := prattLabelProperPowers N
  let D := Finset.Icc 1 N.sqrt ×ˢ Finset.Icc 1 N.log2
  have H : P⊆D.image (fun z : ℕ×ℕ=>z.1^z.2) := by
    intro n hn
    obtain ⟨hI,hp,hNP⟩:=Finset.mem_filter.mp hn
    obtain ⟨p,j,hpp,hj,e⟩:=(isPrimePow_nat_iff n).mp hp
    have hj₂ : 2≤j := by
      by_contra! H
      have H' : j=1 := by omega
      rw [H',pow_one] at e
      exact hNP (e ▸ hpp)
    have hn₀ := (Finset.mem_Icc.mp hI).1
    have hnN := (Finset.mem_Icc.mp hI).2
    have hp₂ : p^2≤N := (Nat.pow_le_pow_right hpp.one_lt.le hj₂).trans (e.symm ▸ hnN)
    have hjN : j≤N.log2 := by
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by norm_num)
      exact (Nat.pow_le_pow_left hpp.two_le _).trans (e.symm ▸ hnN)
    exact Finset.mem_image.mpr ⟨(p,j),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpp.pos,Nat.le_sqrt'.mpr hp₂⟩,Finset.mem_Icc.mpr ⟨hj,hjN⟩⟩,e⟩
  have H' := (Finset.card_le_card H).trans (Finset.card_image_le (f:=fun z : ℕ×ℕ=>z.1^z.2))
  change _≤D.card at H'
  rwa [Finset.card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at H'

theorem pratt_label_proper_power_shift_count (N : ℕ) :
    (prattLabelProperPowersShift N).card≤N.sqrt*N.log2 := by
  let S := prattLabelProperPowersShift N
  have HI : Set.InjOn (fun h : ℕ=>h+1) (S:Set ℕ) := by
    intro a ha b hb H
    change a+1=b+1 at H
    omega
  have HS : S.image (fun h=>h+1)⊆prattLabelProperPowers N := by
    intro x hx
    obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hh).2
  have H := Finset.card_le_card HS
  rw [Finset.card_image_of_injOn HI] at H
  exact H.trans (pratt_label_proper_power_count N)

/-- Sufficient weighted bound for actual proper prime powers: Cauchy
with the true divisor-cube moment, not a maximal τ(n) assertion. -/
theorem pratt_label_proper_power_divisor_sum (N : ℕ) :
    (∑ h∈prattLabelProperPowersShift N,(h.divisors.card:ℝ))≤
      Real.sqrt (((N.sqrt*N.log2:ℕ):ℝ)*(N:ℝ)*(1+Real.log (N:ℝ))^7) := by
  let S := prattLabelProperPowersShift N
  let t (h : ℕ) := (h.divisors.card:ℝ)
  have h2 (h : ℕ) : (t h)^2≤(t h)^3 := by
    by_cases hh : h.divisors.card=0
    · simp [t,hh]
    · have H : 1≤t h := by unfold t; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      rw [pow_succ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H (sq_nonneg (t h))
  have H := Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>1) t
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H
  have HC : (S.card:ℝ)≤((N.sqrt*N.log2:ℕ):ℝ) := by exact_mod_cast pratt_label_proper_power_shift_count N
  have HM : (∑ h∈S,(t h)^2)≤(N:ℝ)*(1+Real.log (N:ℝ))^7 :=
    (Finset.sum_le_sum (s:=S) (fun h _=>h2 h)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun h _ _=>by unfold t; positivity)).trans (pratt_divisor_cube_summatory N))
  have Hsum : 0≤∑ h∈S,t h := Finset.sum_nonneg (fun h _=>by unfold t; positivity)
  change (∑ h∈S,t h)≤_
  rw [←Real.sqrt_sq Hsum]
  exact Real.sqrt_le_sqrt (H.trans ((mul_le_mul HC HM (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    (by positivity)).trans_eq (by ring)))

#print axioms pratt_label_proper_power_divisor_sum
end
end Pratt
