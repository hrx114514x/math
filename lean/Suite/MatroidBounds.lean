import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MatroidBounds
set_option maxHeartbeats 2500000

/-- Eq. (4) of one_third.md: deterministic single-element case analysis.
    The variables are integer counts; s is 1 for a simple label. -/
theorem pivot_count_bound (a b c r s : ℤ)
    (hb : 2 ≤ b) (hab : a ≤ b) (hcb : c ≤ b)
    (hr : 0 ≤ r) (hs : s = 0 ∨ s = 1)
    (h0 : s = 0 → c = 0)
    (hretain : s = 1 → b = 2 → a = 2 → c = 2 → 1 ≤ r) :
    a - r + c - s*(b-1) ≤ 2*(b-1) := by
  rcases hs with hs|hs
  · have hc := h0 hs
    rw [hs, hc]
    omega
  · rw [hs, one_mul]
    by_cases hb2 : b = 2
    · by_cases ha2 : a = 2
      · by_cases hc2 : c = 2
        · have hp := hretain hs hb2 ha2 hc2
          omega
        · omega
      · omega
    · omega

/-- The exact numerical finish of one_third.md §4.
    D is the tight-constraint deficit, T is τ E(s+m), C is τ E(s+2m).
    The structural inequalities are explicit hypotheses, not proved here. -/
theorem one_third_finish
    (k X D V xP τ T C : ℝ)
    (hk : 4 ≤ k) (hX : 0 < X) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hT : 0 ≤ T) (hC : C ≤ 2*T)
    (hp : X - 2*D ≤ xP)
    (hbudget : (k - 1 + 1/k - τ)*X = (k-1)/k^2*(D+V) + T)
    (hcharge : (τ-(k-1))*xP ≤ C) :
    τ ≤ k - 1 + 2/(3*k) := by
  let t := τ-(k-1)
  let a := (k-1)/k^2
  let δ := k-1+1/k-τ
  have hkpos : 0 < k := by linarith
  have hkne : k ≠ 0 := hkpos.ne'
  have hapos : 0 < a := by
    exact div_pos (by linarith) (by positivity)
  by_contra! hcontra
  have htip : 2/(3*k) < t := by unfold t; linarith
  have htpos : 0 < t := lt_trans (by positivity) htip
  have hδtip : 0 < t-2*δ := by
    dsimp [δ]
    have haux : 2/(3*k) = (2/3)*(1/k) := by field_simp
    rw [haux] at htip
    dsimp [t] at *
    linarith
  have hbudget' : δ*X = a*(D+V) + T := hbudget
  have haD : a*D ≤ δ*X := by
    have hav := mul_nonneg hapos.le hV
    nlinarith only [hbudget', hT, hav]
  have hdecreasing : t*(X-2*D) ≤ t*xP :=
    mul_le_mul_of_nonneg_left hp htpos.le
  have hfinish : (t-2*δ)*X ≤ 2*(t-a)*D := by
    have hav := mul_nonneg hapos.le hV
    change t*xP ≤ C at hcharge
    nlinarith only [hdecreasing,hcharge,hC,hbudget',hav]
  have hta : a < t := by
    by_contra! h
    have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hD
    have h3 := mul_pos hδtip hX
    nlinarith only [hfinish, h2, h3]
  have hstep : a ≤ 2*δ := by
    have h1 := mul_le_mul_of_nonneg_left hfinish hapos.le
    have h2 := mul_le_mul_of_nonneg_left haD (show 0 ≤ 2*(t-a) by linarith)
    have h3 : (a-2*δ)*(t*X) ≤ 0 := by nlinarith only [h1,h2]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h3 (mul_pos htpos hX))
  have hδupper : δ < 1/k^2 := by
    have hrewrite : (1 : ℝ)/k^2 = 1/k-a := by
      dsimp [a]
      field_simp
      <;> ring
    rw [hrewrite]
    dsimp [δ,t] at *
    linarith
  have ha_lower : 2/k^2 < a := by
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith
  have h2δ : 2*δ < 2/k^2 := calc
    2*δ < 2*(1/k^2) := mul_lt_mul_of_pos_left hδupper (by norm_num)
    _ = 2/k^2 := by ring
  exact (not_lt_of_ge hstep) (lt_trans h2δ ha_lower)

/-- Rearrangement used in exact_sparse.md §6, Eq. (7).
    total = Y+B+T, M = total − l − Bv, and r is the average missed mass. -/
theorem reciprocal_rearrange
    (d l M r Bv total : ℝ)
    (hd : 0 < d) (_hl : 0 < l) (hM : 0 < M)
    (hden : 0 < d-M+r) (htotal : M = total-l-Bv)
    (h : d*M ≥ l*d*(d/(d-M+r)-1)) :
    total ≤ d+Bv+(1+l/M)*r := by
  have hx : M ≥ l*(d/(d-M+r)-1) := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [h]
  have hy : (l+M)*(d-M+r) ≥ l*d := by
    have h1 := mul_le_mul_of_nonneg_right (show l*d/(d-M+r) ≤ M+l by
      rw [mul_div_assoc]
      linarith) hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h1
    nlinarith only [h1]
  have hz : total - d - Bv - r ≤ l*r/M := by
    apply (le_div_iff₀ hM).mpr
    rw [show total = M+l+Bv by linarith]
    nlinarith only [hy]
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith

/-- Threshold in half.md §1, from the incidence count and the bound on
    the number of positive edges. Does not assert projective-plane rigidity. -/
theorem rigidity_threshold (d η n : ℝ)
    (hd : 2 ≤ d) (he : 0 ≤ η)
    (hn : n ≤ (d+1)*(d-1))
    (hi : (d+1+η)*n ≥ (d+1)*d*(d-η)) :
    1/(2*d-1) ≤ η := by
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ d+1+η by linarith)
  have h' : (d+1)*d*(d-η) ≤ (d+1)*((d+1+η)*(d-1)) := by
    nlinarith only [h,hi]
  have h'' := le_of_mul_le_mul_left (show (d+1)*(d*(d-η)) ≤
    (d+1)*((d+1+η)*(d-1)) by simpa [mul_assoc] using h')
    (show 0 < d+1 by linarith)
  apply (div_le_iff₀ (show 0 < 2*d-1 by linarith)).mpr
  nlinarith only [h'']

/-- Quantitative transfer from Eq. (11)'s counting conclusion to (10)
    in exact_sparse.md §7. The counting conclusion remains a hypothesis. -/
theorem sparse_pivot_budget (k b R D : ℝ)
    (hk : 10^10 ≤ k) (hb : 0 ≤ b) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hc : 3*(k/1000)*(b-R/(k/1000)) ≤ b+1007*R+1500*D) :
    b ≤ 10^6/k*(R+D) := by
  have hkpos : 0 < k := by linarith
  have hkn : k/1000 ≠ 0 := (div_pos hkpos (by norm_num)).ne'
  have heq : 3*(k/1000)*(b-R/(k/1000)) = 3*(k/1000)*b-3*R := by
    have hQR : (k/1000)*(R/(k/1000)) = R := by
      rw [← mul_div_assoc, mul_comm (k/1000) R, mul_div_cancel_right₀ _ hkn]
    rw [mul_sub, mul_assoc (3 : ℝ) (k/1000) (R/(k/1000)), hQR]
  rw [heq] at hc
  have hcoef := mul_le_mul_of_nonneg_right (show k/500 ≤ 3*(k/1000)-1 by linarith) hb
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hkpos).mpr
  nlinarith only [hc,hcoef,hR,hD]

/-- Final contradiction of exact_sparse.md §8 after the geometric and
    probabilistic estimates have been established. -/
theorem sparse_finish (k τ X b R D : ℝ)
    (hk : 10^10 ≤ k) (hX : 0 < X) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hb : b ≤ 10^6/k*(R+D))
    (hcharge : (τ-(k-1))*X ≤ b- (6/100)*R-(5/1000)*D) :
    τ ≤ k-1 := by
  have hkpos : 0 < k := by linarith
  have hcoef : (10^6 : ℝ)/k ≤ 5/1000 := (div_le_iff₀ hkpos).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right hcoef (add_nonneg hR hD)
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ hX
  nlinarith only [hb,h,hcharge,hR]

#print axioms one_third_finish
#print axioms sparse_finish
end MatroidBounds
