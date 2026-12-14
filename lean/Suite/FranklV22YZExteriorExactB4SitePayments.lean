import Suite.FranklV22YZExteriorOriginalFourClassesDebitsClosed

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS16FeaturePayment FranklV22YZE2Paid FranklV22YZS16Paid FranklV22YZFeatureTransfer
open scoped BigOperators
open Classical
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

noncomputable def exactB4Demand (k : Tier) (P : ℝ) : ℝ :=
  match k with
  | .first => 0.20388892*P
  | .ordinaryLow => 0.0000040593
  | .ordinaryHigh => 0.00397453*P
  | .featureLow => 0.00001237
  | .featureHigh => 0.00480046*P

noncomputable def sourceSelectedSite (T : ℝ) (Z : Site I C) (k : Tier) : ℝ :=
  sourceSite T (avg Z) (ent Z) (gat Z) (dt Z) (if k=.first then 0 else recv Z)

/-- The five separate sharp published coefficients. The first tier really
has zero receiving term; the feature-high tier keeps its own coefficient,
not the smaller ordinary-high substitute. -/
theorem actual_site_exact_B4
    (Z : Site I C) (k : Tier) (T stock : ℝ) (hT : 9.55≤T)
    (hw : ∀ j,0≤Z.w j) (hW : ∑ j,Z.w j=1)
    (hx : ∀ j,Z.x j∈Icc (0:ℝ) 1) (hm : 0.61120≤avg Z)
    (hk : category k Z) (HS : 0≤stock)
    (Hordinary : k=.ordinaryLow →
      secondStock (avg Z) (WAvg Z.w fun j=>qRate (Z.x j)) (markEll Z.w Z.x) (markLeak Z.w Z.x)≤stock) :
    exactB4Demand k (gat Z)≤sourceSelectedSite T Z k+0.97*stock := by
  have P0 : 0≤gat Z := actualOptimizer_nonneg Z.w Z.x Z.tr hw hW hx
  have Mark : 0≤0.97*stock := mul_nonneg (by norm_num) HS
  cases k with
  | first =>
    have mS : 0.6112≤WAvg Z.w Z.x := by norm_num [avg] at hm ⊢; exact hm
    have D := FranklV22YZExteriorFirstTier192.actual_first_tier_debit Z.w Z.x Z.tr hw hW hx mS hk
    have F := actual_first_source_payment_from_debit Z.w Z.x Z.tr T hT hw hW hx hm D
    change 0.203888920863*gat Z ≤ sourceSelectedSite T Z .first at F
    exact ((mul_le_mul_of_nonneg_right (by norm_num : (0.20388892:ℝ)≤0.203888920863) P0).trans F).trans
      (le_add_of_nonneg_right Mark)
  | ordinaryLow =>
    have F := actual_low_ordinary_e2_all_T Z.w Z.x Z.tr T hT hw hW hx ⟨hm,hk.1⟩ hk.2
    have A := mul_le_mul_of_nonneg_left (Hordinary rfl) (by norm_num : (0:ℝ)≤0.97)
    have S := add_le_add_left A (sourceSelectedSite T Z .ordinaryLow)
    have E : exactB4Demand .ordinaryLow (gat Z)≤sourceSelectedSite T Z .ordinaryLow+
      0.97*secondStock (avg Z) (WAvg Z.w fun j=>qRate (Z.x j)) (markEll Z.w Z.x) (markLeak Z.w Z.x) := by
      simpa [exactB4Demand,sourceSelectedSite,avg,ent,gat,dt,recv] using F.le
    exact E.trans S
  | ordinaryHigh =>
    change 0.61230≤avg Z ∧ ent Z∈Icc (0.09:ℝ) 0.295 at hk
    have D := FranklV22YZS7OriginalVerified.actual_original_s7_debit Z.w Z.x Z.tr hw hW hx
      ((by norm_num : (0.61135:ℝ)≤0.61230).trans hk.1) hk.2.2
    have F := actual_high_source_payment_from_checked Z.w Z.x Z.tr T 0.61230 0.21576 0.00397453 hT hw hW hx
      (by norm_num) hk.1 (by norm_num [gamma]) FranklV22YZSharpAffineNewDual.original_affine_global
      D (by norm_num [sigma,a,gamma,GE,BE])
    have E : exactB4Demand .ordinaryHigh (gat Z)≤sourceSelectedSite T Z .ordinaryHigh := by
      simpa [exactB4Demand,sourceSelectedSite,avg,ent,gat,dt,recv] using F
    exact E.trans (le_add_of_nonneg_right Mark)
  | featureLow =>
    have F := original_feature_paid Z.w Z.x Z.tr T hT hw hW hx hm
      ((by norm_num : (0.09:ℝ)≤0.295).trans hk.2.1) hk.2.2
    have E : (0.00001237:ℝ)≤0.0000228 := by norm_num
    have L : exactB4Demand .featureLow (gat Z)≤sourceSelectedSite T Z .featureLow := by
      simpa [exactB4Demand,sourceSelectedSite,avg,ent,gat,dt,recv] using E.trans F.le
    exact L.trans (le_add_of_nonneg_right Mark)
  | featureHigh =>
    have F := original_feature_high_paid Z.w Z.x Z.tr T hT hw hW hx hk.1 hk.2.2
    have E := mul_le_mul_of_nonneg_right (by norm_num : (0.00480046:ℝ)≤0.02875) P0
    have L : exactB4Demand .featureHigh (gat Z)≤sourceSelectedSite T Z .featureHigh := by
      simpa [exactB4Demand,sourceSelectedSite,avg,ent,gat,dt,recv] using E.trans F
    exact L.trans (le_add_of_nonneg_right Mark)

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_site_exact_B4
