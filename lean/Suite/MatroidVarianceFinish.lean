import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace MatroidBounds
set_option maxHeartbeats 0

noncomputable def L (k : ℝ) : ℝ :=
  max 3 (k/(k-1) + Real.sqrt ((k/(k-1))^2 + k/2))

theorem spectral_budget (k D V : ℝ) (hk : 4 ≤ k)
    (hD : 0 ≤ D) (hV : 0 ≤ V) :
    2*D/k + (k-1)/k*Real.sqrt (2*D*V/k) ≤ L k*((k-1)/k^2*(D+V)) := by
  let A := k/(k-1)
  let B := Real.sqrt (k/2)
  let ell := A + Real.sqrt (A^2 + k/2)
  let u := Real.sqrt D
  let v := Real.sqrt V
  let w := Real.sqrt (2*D*V/k)
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < k-1 := by linarith
  have hA : 0 < A := div_pos hk0 hd0
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hell : 0 < ell := add_pos_of_pos_of_nonneg hA (Real.sqrt_nonneg _)
  have he : ell^2 = 2*A*ell + B^2 := by
    have hb2 : B^2 = k/2 := Real.sq_sqrt (by positivity)
    have hs2 := Real.sq_sqrt (show 0 ≤ A^2+k/2 by positivity)
    dsimp [ell]
    nlinarith only [hb2,hs2]
  have hu : u^2 = D := Real.sq_sqrt hD
  have hv : v^2 = V := Real.sq_sqrt hV
  have hklin : k*w = 2*B*u*v := by
    have hw : w^2 = 2*D*V/k := Real.sq_sqrt (by positivity)
    have hb2 : B^2 = k/2 := Real.sq_sqrt (by positivity)
    have heq : (k*w)^2 = (2*B*u*v)^2 := calc
      _ = k^2*w^2 := by ring
      _ = _ := by
        rw [hw, mul_pow, mul_pow, mul_pow, hb2, hu, hv]
        field_simp [hk0.ne', hd0.ne'] <;> ring
    have hleft : 0 ≤ k*w := mul_nonneg hk0.le (Real.sqrt_nonneg _)
    have hright : 0 ≤ 2*B*u*v := by
      exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hmm := sq_eq_sq_iff_eq_or_eq_neg.mp heq
    rcases hmm with hh | hh
    · exact hh
    · linarith
  have hq : 2*A*D + k*w ≤ ell*(D+V) := by
    apply le_of_mul_le_mul_left _ hell
    calc
      _ = ell*(2*A*D) + 2*B*u*v*ell := by rw [hklin]; ring
      _ ≤ ell*(2*A*D) + (B*u)^2+(ell*v)^2 := by nlinarith only [sq_nonneg (B*u-ell*v)]
      _ = ell*(ell*(D+V)) := by
        rw [mul_pow, hu, mul_pow, hv]
        calc
          _ = (2*A*ell+B^2)*D+ell^2*V := by ring
          _ = _ := by rw [← he]; ring
  have hweight : 0 ≤ (k-1)/k^2 := by positivity
  have hweight' : 0 ≤ (k-1)/k^2*(D+V) := mul_nonneg hweight (add_nonneg hD hV)
  calc
    _ = ((k-1)/k^2)*(2*A*D+k*w) := by
      dsimp only [A,w]
      field_simp [hk0.ne', hd0.ne'] <;> ring
    _ ≤ ((k-1)/k^2)*(ell*(D+V)) := mul_le_mul_of_nonneg_left hq hweight
    _ = ell*((k-1)/k^2*(D+V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hweight'

/-- The exact Part I estimate in general.tex from its density/closure identities
    and the unweakened exceptional-term inequality. -/
theorem variance_finish (k X D V T Δ τ : ℝ) (hk : 4 ≤ k) (hX : 0 < X)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hgap : (k-1+1/k-τ)*X = (k-1)/k^2*(D+V)+T)
    (hΔ : Δ ≤ 2*D/k + (k-1)/k*Real.sqrt (2*D*V/k))
    (hcharge : (τ-(k-1))*X ≤ Δ + 3*T) :
    τ ≤ k-1+1/k-1/(k*(1+L k)) := by
  have hL : 3 ≤ L k := le_max_left _ _
  have hbudget := hΔ.trans (spectral_budget k D V hk hD hV)
  have hcost := mul_le_mul_of_nonneg_right hL hT
  have hstep : (τ-(k-1))*X ≤ L k*((k-1+1/k-τ)*X) := by
    rw [hgap, mul_add]
    linarith
  have hs : τ-(k-1) ≤ L k*(k-1+1/k-τ) := by
    apply le_of_mul_le_mul_right _ hX
    simpa only [mul_assoc] using hstep
  have hk0 : 0 < k := by linarith
  have hden : 0 < 1+L k := by linarith
  have hm : τ ≤ (k-1+1/k) - (1/k)/(1+L k) := by
    have haux : (1/k) ≤ (k-1+1/k-τ)*(1+L k) := by nlinarith only [hs]
    have htmp := (div_le_iff₀ hden).mpr haux
    linarith
  rw [div_div] at hm
  exact hm

#print axioms spectral_budget
#print axioms variance_finish
end MatroidBounds
