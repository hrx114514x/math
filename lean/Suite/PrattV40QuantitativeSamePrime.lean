import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod

namespace QuantitativePratt
open scoped BigOperators

/-- For distinct tested times in the virtual process, the intervening
offset is positive. Thus a same-prime hit at both times has at most
`(M / p + 1) * (N / p)` realizations in the fixed product part. -/
theorem same_prime_offset_count (p M N x : ℕ) (hp : p.Prime)
    (hpM : ¬p ∣ M) :
    (((Finset.range M).product (Finset.range N)).filter
      (fun cd => 0 < cd.2 ∧ cd.1 ≡ x [MOD p] ∧
        cd.1 + M * cd.2 ≡ x [MOD p])).card ≤ (M / p + 1) * (N / p) := by
  classical
  let S := ((Finset.range M).product (Finset.range N)).filter
      (fun cd => 0 < cd.2 ∧ cd.1 ≡ x [MOD p] ∧
        cd.1 + M * cd.2 ≡ x [MOD p])
  let T := (Finset.range (M / p + 1)).product (Finset.range (N / p))
  let f : ℕ × ℕ → ℕ × ℕ := fun cd => (cd.1 / p, cd.2 / p - 1)
  have hc (cd : ℕ × ℕ) (hcd : cd ∈ S) :
      cd.1 < M ∧ cd.2 < N ∧ 0 < cd.2 ∧ cd.1 % p = x % p ∧ cd.2 % p = 0 := by
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcd).1
    obtain ⟨hpos, h₁, h₂⟩ := (Finset.mem_filter.mp hcd).2
    have hs := h₁.trans h₂.symm
    have hdiv := (Nat.modEq_iff_dvd' (Nat.le_add_right cd.1 (M * cd.2))).mp hs
    rw [Nat.add_sub_cancel_left] at hdiv
    exact ⟨Finset.mem_range.mp hc, Finset.mem_range.mp hd, hpos, h₁,
      Nat.mod_eq_zero_of_dvd ((hp.dvd_mul.mp hdiv).resolve_left hpM)⟩
  have hpos (cd : ℕ × ℕ) (hcd : cd ∈ S) : 0 < cd.2 / p := by
    obtain ⟨_, _, h0, _, hmod⟩ := hc cd hcd
    have H := Nat.div_add_mod cd.2 p
    rw [hmod, Nat.add_zero] at H
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at H
    omega
  have hsub : S.image f ⊆ T := by
    intro uv huv
    obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp huv
    obtain ⟨h1,h2,_,_,_⟩ := hc cd hcd
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right h1.le)
    · have hh : cd.2 / p ≤ N / p := Nat.div_le_div_right h2.le
      have hp0 := hpos cd hcd
      dsimp [f]
      omega
  have hinj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    intro cd hcd ef hef heq
    obtain ⟨_,_,_,hc1,hc2⟩ := hc cd hcd
    obtain ⟨_,_,_,he1,he2⟩ := hc ef hef
    have heq1 := congrArg Prod.fst heq
    have heq2 := congrArg Prod.snd heq
    have hcd2 := hpos cd hcd
    have hef2 := hpos ef hef
    dsimp [f] at heq1 heq2
    have heq2' : cd.2 / p = ef.2 / p := by omega
    apply Prod.ext
    · exact (Nat.div_add_mod cd.1 p).symm.trans (by rw [heq1,hc1,←he1,Nat.div_add_mod])
    · exact (Nat.div_add_mod cd.2 p).symm.trans (by rw [heq2', hc2, ←he2, Nat.div_add_mod])
  have result := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at result
  simpa [S, T] using result

/-- The source's fixed-product two-time bound before summing over
possible products. No Fourier input is needed for diagonal prime pairs. -/
theorem same_prime_offset_mass (p M N x : ℕ) (hp : p.Prime)
    (hpM : ¬p ∣ M) (hpM' : p ≤ M) (hN : 0 < N)
    (a : ℕ × ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ cd, a cd ≤ R / ((M : ℝ) * N)) :
    (∑ cd ∈ ((Finset.range M).product (Finset.range N)).filter
      (fun cd => 0 < cd.2 ∧ cd.1 ≡ x [MOD p] ∧
        cd.1 + M * cd.2 ≡ x [MOD p]), a cd) ≤ 2 * R / (p : ℝ)^2 := by
  let A := ((Finset.range M).product (Finset.range N)).filter
    (fun cd => 0 < cd.2 ∧ cd.1 ≡ x [MOD p] ∧ cd.1 + M * cd.2 ≡ x [MOD p])
  have hpc : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hMc : (0 : ℝ) < M := by exact_mod_cast hp.pos.trans_le hpM'
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN
  have hMP : (1 : ℝ) ≤ (M : ℝ) / p := (le_div_iff₀ hpc).2 (by rw [one_mul]; exact_mod_cast hpM')
  have hdiv (u : ℕ) : ((u / p : ℕ) : ℝ) ≤ (u : ℝ) / p := by
    apply (le_div_iff₀ hpc).2
    exact_mod_cast Nat.div_mul_le_self u p
  have hcard : (A.card : ℝ) ≤ (2 * (M : ℝ) / p) * ((N : ℝ) / p) := by
    have h₁ : (A.card : ℝ) ≤ (((M / p : ℕ) : ℝ) + 1) * ((N / p : ℕ) : ℝ) := by
      exact_mod_cast same_prime_offset_count p M N x hp hpM
    apply h₁.trans
    apply mul_le_mul _ (hdiv N) (by positivity) (by positivity)
    rw [mul_div_assoc]
    linarith [hdiv M]
  calc
    ∑ cd ∈ A, a cd ≤ ∑ cd ∈ A, R / ((M : ℝ) * N) := Finset.sum_le_sum (fun cd _ => ha cd)
    _ = (A.card : ℝ) * (R / ((M : ℝ) * N)) := by simp
    _ ≤ ((2 * (M : ℝ) / p) * ((N : ℝ) / p)) * (R / ((M : ℝ) * N)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

#print axioms same_prime_offset_mass

#print axioms same_prime_offset_count
end QuantitativePratt
