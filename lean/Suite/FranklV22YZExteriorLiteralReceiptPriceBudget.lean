import Suite.FranklV22YZExteriorLiteralConditionalCategory

namespace FranklV22YZExteriorLiteralReceiptPriceBudget
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open FranklV22YZLateS30RawPayments
open FranklV22YZEarlyCountCurvature (KL)
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

theorem actual_nested_category_kl_nonnegative (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) (f : F) (f0 : 0<commonMass p fine f) :
    0≤finiteKL (categoryLaw p fine d next f) (categoryLaw p coarse d next (down f)) := by
  apply finiteKL_nonnegative
  · intro k
    exact event_nonneg _ ((common_law_exact_factor p fine d p0 p1).2.2.1 f) _
  · intro k
    exact event_nonneg _ ((common_law_exact_factor p coarse d p0 p1).2.2.1 (down f)) _
  · exact categoryLaw_normalized p p0 p1 fine d next f
  · exact categoryLaw_normalized p p0 p1 coarse d next (down f)
  · intro k W
    obtain ⟨a,J,B⟩ := (categoryLaw_positive_iff p p0 p1 fine d next f k).mp W
    obtain ⟨D,U⟩ := (positive_common_support p p0 p1 fine d f0 a).mp B
    have H : coarse a=down f := by rw [R,D]
    have C0 : 0<commonMass p coarse (down f) := H ▸ common_receipt_mass_positive_of_witness p p0 coarse a U
    have V := (positive_common_support p p0 p1 coarse d C0 a).mpr ⟨H,U⟩
    exact (categoryLaw_positive_iff p p0 p1 coarse d next (down f) k).mpr ⟨a,J,V⟩

/-- A restriction of the true fine law, including the probability of other
conditionally independent returns carrying marks, never spends more than the
one-return categorical information budget. The coarse event may be chosen
from its true own predecessor, not from the refined receipt. -/
theorem actual_discounted_binary_price_budget (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (coarse : A→C) (fine : A→F) (down : F→C) (R : ∀ a,coarse a=down (fine a))
    (d : A) (next : A→K) (E : C→K→Prop) (δ : F→ℝ)
    (δ0 : ∀ f,0≤δ f) (δ1 : ∀ f,δ f≤1) :
    (∑ f,commonMass p fine f * (δ f*
      KL (oneReturnEvent (commonLaw p fine d f) (fun a=>E (down f) (next a)))
         (oneReturnEvent (commonLaw p coarse d (down f)) (fun a=>E (down f) (next a)))))≤
     countReceiptInfo (commonMass p fine) (categoryLaw p fine d next)
                      (fun f=>categoryLaw p coarse d next (down f)) := by
  unfold countReceiptInfo
  apply sum_le_sum
  intro f _
  have N := (common_law_exact_factor p fine d p0 p1).1 f
  rcases le_iff_eq_or_lt.mp N with Z|U
  · rw [←Z,zero_mul,zero_mul]
  · apply mul_le_mul_of_nonneg_left _ U.le
    have H := actual_fine_binary_receipt_charge p p0 p1 coarse fine down R d next E f U
    have D := actual_nested_category_kl_nonnegative p p0 p1 coarse fine down R d next f U
    exact (mul_le_mul_of_nonneg_left H (δ0 f)).trans (by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (δ1 f) D)

end FranklV22YZExteriorLiteralReceiptPriceBudget
#print axioms FranklV22YZExteriorLiteralReceiptPriceBudget.actual_discounted_binary_price_budget
