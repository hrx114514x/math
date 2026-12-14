import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace FranklV10MaskedLogCertificate
open Finset Real
noncomputable section

def oddTerm (x : ℝ) (k : ℕ) := 2*(1/(2*(k:ℝ)+1))*x^(2*k+1)
def oddPartial (x : ℝ) (n : ℕ) := ∑ k∈range n,oddTerm x k
def oddTailBound (x : ℝ) (n : ℕ) := 2*(1/(2*(n:ℝ)+1))*x^(2*n+1)/(1-x^2)

/-- Exact geometric tail certificate for the odd logarithm series,
with directed (not floating-point) inequalities. -/
theorem odd_log_enclosure {x : ℝ} (hx : 0≤x) (hx' : x<1) (n : ℕ) :
    oddPartial x n≤log (1+x)-log (1-x) ∧
      log (1+x)-log (1-x)≤oddPartial x n+oddTailBound x n := by
  have ha : |x|<1 := by rwa [abs_of_nonneg hx]
  have hs : HasSum (oddTerm x) (log (1+x)-log (1-x)) := hasSum_log_sub_log_of_abs_lt_one ha
  have hshift : Summable (fun k => oddTerm x (k+n)) := (summable_nat_add_iff n).mpr hs.summable
  have htotal : oddPartial x n+∑' k : ℕ,oddTerm x (k+n)=log (1+x)-log (1-x) := by
    rw [oddPartial,hs.summable.sum_add_tsum_nat_add,hs.tsum_eq]
  have ht₀ : 0≤∑' k : ℕ,oddTerm x (k+n) := tsum_nonneg (fun k => by unfold oddTerm; positivity)
  let a := 2*(1/(2*(n:ℝ)+1))*x^(2*n+1)
  have hx2 : x^2<1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx'.le)]
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left a
  have hcomp (k : ℕ) : oddTerm x (k+n) ≤ a*(x^2)^k := by
    have hp : x^(2*(k+n)+1)=x^(2*n+1)*(x^2)^k := by
      have hn : 2*(k+n)+1=(2*n+1)+2*k := by omega
      rw [hn,pow_add,pow_mul]
    have hle : (1:ℝ)/(2*((k+n:ℕ):ℝ)+1) ≤ 1/(2*(n:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    unfold oddTerm a
    rw [hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (pow_nonneg hx _)) (pow_nonneg (sq_nonneg x) _)
  have ht₁ := hshift.tsum_le_tsum hcomp hgeo.summable
  rw [hgeo.tsum_eq] at ht₁
  change (∑' k : ℕ,oddTerm x (k+n))≤a*(1-x^2)⁻¹ at ht₁
  change (∑' k : ℕ,oddTerm x (k+n))≤oddTailBound x n at ht₁
  constructor <;> linarith only [htotal,ht₀,ht₁]

/-- A log enclosure for any real argument at least one. A rational
input yields finite rational expressions on both sides. -/
theorem log_enclosure_of_one_le {z : ℝ} (hz : 1≤z) (n : ℕ) :
    let x := (z-1)/(z+1)
    oddPartial x n≤log z ∧ log z≤oddPartial x n+oddTailBound x n := by
  dsimp only
  let x := (z-1)/(z+1)
  have hz₁ : 0<z+1 := by linarith
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr hz) hz₁.le
  have hx' : x<1 := (div_lt_one hz₁).mpr (by linarith)
  have hh := odd_log_enclosure hx hx' n
  have he : (1+x)/(1-x)=z := by
    unfold x
    field_simp [hz₁.ne']
    ring
  have hh' : log z=log (1+x)-log (1-x) := by
    rw [← Real.log_div (by linarith : 1+x≠0) (sub_pos.mpr hx').ne',he]
  simpa only [hh'] using hh

end
end FranklV10MaskedLogCertificate
#print axioms FranklV10MaskedLogCertificate.odd_log_enclosure
#print axioms FranklV10MaskedLogCertificate.log_enclosure_of_one_le
