import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q]

/-- Mass of length-n block paths with at least k successful blocks.
The two kernels weight actual success and failure transitions separately. -/
def atLeastBlockCount (A B : Q → Q → ℝ) : ℕ → ℕ → Q → ℝ
  | 0, k, _ => if k = 0 then 1 else 0
  | n+1, k, q => ∑ r, (B q r * atLeastBlockCount A B n k r +
      A q r * atLeastBlockCount A B n (k-1) r)

def tiltedBlockMass (K : Q → Q → ℝ) : ℕ → Q → ℝ
  | 0, _ => 1
  | n+1, q => ∑ r, K q r * tiltedBlockMass K n r

theorem tiltedBlockMass_nonneg (K : Q → Q → ℝ) (hK : ∀ q r, 0 ≤ K q r) :
    ∀ n q, 0 ≤ tiltedBlockMass K n q := by
  intro n
  induction n with
  | zero => simp [tiltedBlockMass]
  | succ n ih =>
    exact fun q => Finset.sum_nonneg (fun r _ => mul_nonneg (hK q r) (ih r))

theorem tiltedBlockMass_row (K : Q → Q → ℝ) (hK : ∀ q r, 0 ≤ K q r)
    (T : ℝ) (ht : 0 ≤ T) (hrow : ∀ q, ∑ r, K q r ≤ T) :
    ∀ n q, tiltedBlockMass K n q ≤ T^n := by
  intro n
  induction n with
  | zero => simp [tiltedBlockMass]
  | succ n ih =>
    intro q
    simp only [tiltedBlockMass]
    calc
      _ ≤ ∑ r, K q r * T^n := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r) (hK q r))
      _ = (∑ r, K q r) * T^n := (Finset.sum_mul _ _ _).symm
      _ ≤ T^n * T := by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hrow q) (pow_nonneg ht n)
      _ = _ := (pow_succ _ _).symm

theorem count_dominated_by_tilt (A B : Q → Q → ℝ) (u : ℝ)
    (hu : 1 ≤ u) (hA : ∀ q r, 0 ≤ A q r) (hB : ∀ q r, 0 ≤ B q r) :
    ∀ n k q, u^k * atLeastBlockCount A B n k q ≤
      tiltedBlockMass (fun q r => B q r + u * A q r) n q := by
  have hu0 : 0 ≤ u := by linarith
  have hK (q r : Q) : 0 ≤ B q r + u*A q r := add_nonneg (hB q r) (mul_nonneg hu0 (hA q r))
  intro n
  induction n with
  | zero =>
    intro k q
    by_cases h : k = 0 <;> simp [atLeastBlockCount, tiltedBlockMass, h]
  | succ n ih =>
    intro k q
    simp only [atLeastBlockCount, tiltedBlockMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    let C := tiltedBlockMass (fun q r => B q r + u * A q r) n r
    have h₁ : u^k * (B q r * atLeastBlockCount A B n k r) ≤ B q r * C := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih k r) (hB q r)
    have h₂ : u^k * (A q r * atLeastBlockCount A B n (k-1) r) ≤ u * A q r * C := by
      cases k with
      | zero =>
        simp only [pow_zero, Nat.zero_sub, one_mul]
        have h0 : atLeastBlockCount A B n 0 r ≤ C := by simpa using ih 0 r
        have hC := tiltedBlockMass_nonneg _ hK n r
        exact (mul_le_mul_of_nonneg_left h0 (hA q r)).trans
          (by simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right hu (mul_nonneg (hA q r) hC))
      | succ l =>
        simp only [Nat.add_sub_cancel, pow_succ]
        calc
          _ = (u*A q r) * (u^l * atLeastBlockCount A B n l r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih l r) (mul_nonneg hu0 (hA q r))
    change u^k * (B q r * atLeastBlockCount A B n k r +
      A q r * atLeastBlockCount A B n (k-1) r) ≤ (B q r + u*A q r)*C
    rw [mul_add, add_mul]
    exact add_le_add h₁ h₂

/-- The original successive-conditioning step can use an exponential
tilt instead of an entropy/binomial count. No block independence is used. -/
theorem many_admissible_block_paths (A B : Q → Q → ℝ) (δ u : ℝ)
    (hδ : δ ≤ 1) (hu : 1 ≤ u)
    (hA : ∀ q r, 0 ≤ A q r) (hB : ∀ q r, 0 ≤ B q r)
    (hRow : ∀ q, ∑ r, (A q r + B q r) ≤ 1)
    (hPass : ∀ q, ∑ r, A q r ≤ 1-δ) (n k : ℕ) (q : Q) :
    atLeastBlockCount A B n k q ≤ (1+(u-1)*(1-δ))^n/u^k := by
  let T := 1+(u-1)*(1-δ)
  have hu0 : 0 < u := (by norm_num : (0:ℝ)<1).trans_le hu
  have hT : 0 ≤ T := add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hδ))
  have hK (q r : Q) : 0 ≤ B q r + u*A q r := add_nonneg (hB q r) (mul_nonneg hu0.le (hA q r))
  have hR (q : Q) : (∑ r, (B q r + u*A q r)) ≤ T := by
    calc
      _ = ∑ r, ((A q r+B q r) + (u-1)*A q r) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ r, (A q r+B q r)) + (u-1)*∑ r, A q r := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (hRow q) (mul_le_mul_of_nonneg_left (hPass q) (sub_nonneg.mpr hu))
  apply (le_div_iff₀ (pow_pos hu0 k)).2
  rw [mul_comm]
  exact (count_dominated_by_tilt A B u hu hA hB n k q).trans (tiltedBlockMass_row _ hK T hT hR n q)

/-- The tilted recurrence gives a genuine uniform exponential loss for
any prescribed fixed fraction sufficiently close to one. This substitutes
a one-line tilt for the original entropy estimate, with the same conclusion. -/
theorem many_admissible_block_paths_exp (A B : Q → Q → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hA : ∀ q r, 0 ≤ A q r) (hB : ∀ q r, 0 ≤ B q r)
    (hRow : ∀ q, ∑ r, (A q r + B q r) ≤ 1)
    (hPass : ∀ q, ∑ r, A q r ≤ 1-δ) :
    ∃ theta c : ℝ, 0 < theta ∧ theta ≤ 1/2 ∧ 0 < c ∧
      ∀ n k : ℕ, ∀ q, (1-theta)*(n:ℝ) ≤ k →
        atLeastBlockCount A B n k q ≤ Real.exp (-c*n) := by
  let D := Real.log 2 - Real.log (2-δ)
  have hD : 0 < D := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD2 : D ≤ Real.log 2 := sub_le_self _ (Real.log_nonneg (by linarith))
  let theta := D / (2*Real.log 2)
  let c := D / 2
  refine ⟨theta,c,by dsimp [theta]; positivity,?_,by dsimp [c]; positivity,?_⟩
  · apply (div_le_iff₀ (mul_pos (by norm_num) hlog)).2
    convert hD2 using 1 <;> ring
  · intro n k q hk
    have h := many_admissible_block_paths A B δ 2 hδ (by norm_num) hA hB hRow hPass n k q
    have e : (1+(2-1)*(1-δ) : ℝ) = 2-δ := by ring
    rw [e] at h
    apply h.trans
    have ee : (2-δ)^n / (2:ℝ)^k =
        Real.exp ((n:ℝ)*Real.log (2-δ) - (k:ℝ)*Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith : 0 < 2-δ), Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [ee]
    apply (Real.exp_le_exp).2
    have hl : theta * Real.log 2 = c := by
      dsimp [theta,c]
      field_simp <;> ring
    have H := mul_le_mul_of_nonneg_right hk hlog.le
    have hln := congrArg (fun x : ℝ => x*n) hl
    dsimp [c,D] at *
    nlinarith

/-- Same exact row recurrence for the preceding “many deficient
windows” step, exploiting the very small available pass row bound. -/
theorem rare_block_count_tail (A B : Q → Q → ℝ) (d theta : ℝ)
    (hd : 0 < d) (htheta : 0 < theta) (hsmall : Real.exp (-d) ≤ theta*d/2)
    (hA : ∀ q r, 0 ≤ A q r) (hB : ∀ q r, 0 ≤ B q r)
    (hRow : ∀ q, ∑ r, (A q r + B q r) ≤ 1)
    (hPass : ∀ q, ∑ r, A q r ≤ Real.exp (-2*d))
    (n k : ℕ) (q : Q) (hk : theta*(n:ℝ) ≤ k) :
    atLeastBlockCount A B n k q ≤ Real.exp (-(theta*d/2)*n) := by
  let delta := 1 - Real.exp (-2*d)
  have hdelta : delta ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  have hu : 1 ≤ Real.exp d := (Real.one_le_exp_iff).2 hd.le
  have hh := many_admissible_block_paths A B delta (Real.exp d) hdelta hu hA hB hRow
    (by dsimp [delta]; simpa only [sub_sub_cancel] using hPass) n k q
  have hbase : 1 + (Real.exp d - 1) * (1 - delta) ≤ Real.exp (Real.exp (-d)) := by
    have he : Real.exp d * Real.exp (-2*d) = Real.exp (-d) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [delta]
    rw [sub_sub_cancel, sub_mul, he, one_mul]
    have h0 := Real.exp_nonneg (-2*d)
    have h1 := Real.add_one_le_exp (Real.exp (-d))
    linarith
  have hbase0 : 0 ≤ 1 + (Real.exp d - 1) * (1 - delta) :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hdelta))
  refine hh.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase n)
    (pow_nonneg (Real.exp_nonneg d) k)).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  apply (Real.exp_le_exp).2
  have h1 := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hk hd.le
  nlinarith

#print axioms rare_block_count_tail

#print axioms many_admissible_block_paths_exp

#print axioms many_admissible_block_paths
end
end QuantitativePratt
