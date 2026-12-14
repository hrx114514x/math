import Suite.PPTV22NoisyEndpoint
import Suite.PPTV22ScaledForward
import Mathlib.Data.Real.Archimedean

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

/-- Fixed witness on the unpadded corner tolerates enough added
identity weight, with an explicit threshold and no closure premise. -/
theorem linear_witness_robust_identity (X : C) (q : C→ₗ[ℝ]ℝ)
    (h : ∀ Y, productSeparable Y → 0≤q Y) (neg : q X<0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0≤t → t≤δ → ¬productSeparable (X+t•(1:C)) := by
  let w := q (1:C)
  let d := (-q X)/(2*(|w|+1))
  have dp : 0<d := div_pos (by linarith) (by positivity)
  refine ⟨d,dp,fun t t0 td hs => ?_⟩
  have ne := h _ hs
  rw [map_add,map_smul,smul_eq_mul] at ne
  have a := mul_le_mul_of_nonneg_left (le_abs_self w) t0
  have b := mul_le_mul_of_nonneg_right td (abs_nonneg w)
  have dc : d*(2*(|w|+1))=-q X := by
    unfold d
    exact div_mul_cancel₀ _ (by positivity)
  change 0 ≤ q X+t*w at ne
  nlinarith [dp, abs_nonneg w]

theorem linear_witness_robust_large_padding (X : C) (q : C→ₗ[ℝ]ℝ)
    (h : ∀ Y, productSeparable Y → 0≤q Y) (neg : q X<0)
    (a b : ℝ) (ap : 0<a) (b0 : 0≤b) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ¬productSeparable ((a:ℂ)•X+((b/(n:ℝ):ℝ):ℂ)•(1:C)) := by
  obtain ⟨δ,δp,hh⟩ := linear_witness_robust_identity X q h neg
  obtain ⟨N,Np⟩ := exists_nat_gt (max 0 (b/(a*δ)))
  refine ⟨N,fun n nN hs => ?_⟩
  have npos : 0<(n:ℝ) := (le_max_left _ _).trans_lt (Np.trans_le (by exact_mod_cast nN))
  let t := b/(n:ℝ)/a
  have htb : t≤δ := by
    have nd : b/(a*δ)<(n:ℝ) := (le_max_right _ _).trans_lt (Np.trans_le (by exact_mod_cast nN))
    have hprod := (div_lt_iff₀ (mul_pos ap δp)).mp nd
    apply (div_le_iff₀ ap).mpr
    apply (div_le_iff₀ npos).mpr
    nlinarith
  have eq : (a:ℂ)•X+((b/(n:ℝ):ℝ):ℂ)•(1:C)=(a:ℂ)•(X+t•(1:C)) := by
    rw [smul_add]
    congr 1
    change ((b/(n:ℝ):ℝ):ℂ)•(1:C)=(a:ℂ)•((t:ℂ)•(1:C))
    rw [smul_smul,← Complex.ofReal_mul]
    congr 2
    unfold t
    field_simp
    ring
  rw [eq,productSeparable_positive_scale_iff _ a ap] at hs
  exact hh t (by dsimp [t]; positivity) htb hs

#print axioms linear_witness_robust_large_padding
end
end LeanSuite.PPTSlot
