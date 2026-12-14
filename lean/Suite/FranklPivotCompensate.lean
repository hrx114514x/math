import Suite.FranklPivotPrice
import Suite.FranklPivotProfiles

namespace FranklPivotPrice
open Real Finset

/-- Removing the pivot factor when it is at least 2/3 cannot raise a
terminal witness of original visibility at most 1/2 above 3/4. -/
theorem remove_pivot_terminal_discount {p a : ℝ} (hp : 2/3 ≤ p) (ha : 0 ≤ a)
    (hvis : p*a ≤ 1/2) : a ≤ 3/4 := by
  have h := mul_le_mul_of_nonneg_right hp ha
  linarith

/-- On the first row of a three-valued pivot, a witness whose pivot threshold
is also first competes directly for the pivot visibility maximum. -/
theorem remove_pivot_first_discount {q b a : ℝ} (hq : q ≤ 1/10) (hb : 1/2 ≤ b)
    (ha : 0 ≤ a) (hvis : b*a ≤ q) : a ≤ 1/5 := by
  have h := mul_le_mul_of_nonneg_right hb ha
  linarith

theorem terminal_charge_of_two_savings {A : Type*} [DecidableEq A] (S : Finset A)
    (L U : A → ℝ) {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu : ∀ x ∈ S, L x ≤ U x) {m q : ℝ} (hm : 1 < m) (hq : 0 < q)
    (hU : (∑ x ∈ S, U x) ≤ -log q)
    (hL : 0 ≤ ∑ x ∈ S, L x)
    (hsa : harmonic (m-1)/4 ≤ U a-L a)
    (hsb : harmonic (m-1)/4 ≤ U b-L b) :
    harmonic (m-1)*q ≤ charge m (m-1) (exp (-(∑ x ∈ S, L x))) := by
  have h := FranklPivotProfiles.two_savings S L U ha hb hab hu (harmonic (m-1)) hsa hsb
  have hL' : (∑ x ∈ S, L x) ≤ -log q - harmonic (m-1)/2 := by linarith
  have he : exp (-(∑ x ∈ S, L x)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; linarith
  exact terminal_charge hm hq.le he (exp_boost_of_loss hq hL')

theorem first3_charge_of_two_savings {A : Type*} [DecidableEq A] (S : Finset A)
    (L U : A → ℝ) {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu : ∀ x ∈ S, L x ≤ U x) {q : ℝ} (hq : 0 < q)
    (hU : (∑ x ∈ S, U x) ≤ -log q)
    (hL : 0 ≤ ∑ x ∈ S, L x)
    (hsa : harmonic 2/4 ≤ U a-L a)
    (hsb : harmonic 2/4 ≤ U b-L b) :
    harmonic 1*q ≤ charge 3 1 (exp (-(∑ x ∈ S, L x))) := by
  have h := FranklPivotProfiles.two_savings S L U ha hb hab hu (harmonic 2) hsa hsb
  have hL' : (∑ x ∈ S, L x) ≤ -log q - harmonic 2/2 := by linarith
  have he : exp (-(∑ x ∈ S, L x)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; linarith
  exact first3_charge hq.le he (exp_boost_of_loss hq hL')

end FranklPivotPrice

#print axioms FranklPivotPrice.terminal_charge_of_two_savings
#print axioms FranklPivotPrice.first3_charge_of_two_savings
