import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- For any intervening offsets and any fixed products, actual
distinct-prime hit pairs have at most one old offset per CRT period. -/
theorem distinct_prime_offset_count (p q M N x y : ℕ) (hpq : p.Coprime q) :
    (((Finset.range M).product (Finset.range N)).filter
      (fun cd => cd.1 ≡ x [MOD p] ∧ cd.1 + M * cd.2 ≡ y [MOD q])).card ≤
      (M / (p*q) + 1) * N := by
  classical
  let S := ((Finset.range M).product (Finset.range N)).filter
    (fun cd => cd.1 ≡ x [MOD p] ∧ cd.1 + M * cd.2 ≡ y [MOD q])
  let T := (Finset.range (M / (p*q) + 1)).product (Finset.range N)
  let f : ℕ × ℕ → ℕ × ℕ := fun cd => (cd.1 / (p*q), cd.2)
  have hsub : S.image f ⊆ T := by
    intro uv huv
    obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp huv
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcd).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp h1).le)), h2⟩
  have hinj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    intro cd hcd ef hef heq
    have hc := (Finset.mem_filter.mp hcd).2
    have he := (Finset.mem_filter.mp hef).2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [f] at h1 h2
    have hq := hc.2.trans he.2.symm
    rw [h2] at hq
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp
      ⟨hc.1.trans he.1.symm, Nat.ModEq.add_right_cancel' _ hq⟩
    change cd.1 % (p*q) = ef.1 % (p*q) at hmod
    apply Prod.ext _ h2
    exact (Nat.div_add_mod cd.1 (p*q)).symm.trans (by rw [h1,hmod,Nat.div_add_mod])
  have result := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at result
  simpa [S, T] using result

/-- The source's cross-prime probability majorant in a specified pair of products,
given the pointwise word-weight majorant. -/
theorem distinct_prime_offset_mass (p q M N x y : ℕ) (hpq : p.Coprime q)
    (hp : 0 < p) (hq : 0 < q) (hpqM : p*q ≤ M) (hN : 0 < N)
    (a : ℕ × ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ cd, a cd ≤ R / ((M : ℝ) * N)) :
    (∑ cd ∈ ((Finset.range M).product (Finset.range N)).filter
      (fun cd => cd.1 ≡ x [MOD p] ∧ cd.1 + M * cd.2 ≡ y [MOD q]), a cd) ≤
      2 * R / ((p : ℝ) * q) := by
  let A := ((Finset.range M).product (Finset.range N)).filter
    (fun cd => cd.1 ≡ x [MOD p] ∧ cd.1 + M * cd.2 ≡ y [MOD q])
  have hpc : (0 : ℝ) < p := by exact_mod_cast hp
  have hqc : (0 : ℝ) < q := by exact_mod_cast hq
  have hMc : (0 : ℝ) < M := by exact_mod_cast (Nat.mul_pos hp hq).trans_le hpqM
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN
  have hMP : (1 : ℝ) ≤ (M : ℝ) / ((p : ℝ) * q) := (le_div_iff₀ (by positivity)).2 (by
    rw [one_mul]; exact_mod_cast hpqM)
  have hdiv : (((M / (p*q) : ℕ)) : ℝ) ≤ (M : ℝ) / ((p : ℝ) * q) := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast Nat.div_mul_le_self M (p*q)
  have hcard : (A.card : ℝ) ≤ (2 * (M : ℝ) / ((p : ℝ) * q)) * (N : ℝ) := by
    have h₁ : (A.card : ℝ) ≤ (((M / (p*q) : ℕ) : ℝ) + 1) * (N : ℝ) := by
      exact_mod_cast distinct_prime_offset_count p q M N x y hpq
    apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ hNc.le
    rw [mul_div_assoc]
    linarith
  calc
    ∑ cd ∈ A, a cd ≤ ∑ cd ∈ A, R / ((M : ℝ) * N) := Finset.sum_le_sum (fun cd _ => ha cd)
    _ = (A.card : ℝ) * (R / ((M : ℝ) * N)) := by simp
    _ ≤ ((2 * (M : ℝ) / ((p : ℝ) * q)) * N) * (R / ((M : ℝ) * N)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp <;> ring

#print axioms distinct_prime_offset_count
#print axioms distinct_prime_offset_mass
end QuantitativePratt
