import Suite.FranklV22YZE2Paid
import Suite.FranklV22YZS16Paid
namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS16FeaturePayment FranklV22YZE2Paid FranklV22YZS16Paid FranklV22YZFeatureTransfer
open scoped BigOperators

inductive Tier
  | first | ordinaryLow | ordinaryHigh | featureLow | featureHigh
  deriving DecidableEq

structure Site (I C : Type*) where
  w : I→ℝ
  x : I→ℝ
  tr : I→C

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
noncomputable def avg (Z : Site I C) := WAvg Z.w Z.x
noncomputable def ent (Z : Site I C) := WAvg Z.w (fun i=>h (Z.x i))
noncomputable def gat (Z : Site I C) := actualWeightedOptimizer Z.w Z.x Z.tr
noncomputable def dt (Z : Site I C) := debit Z.w Z.x
noncomputable def feat (Z : Site I C) := WAvg Z.w (fun i=>chi (Z.x i))
noncomputable def recv (Z : Site I C) := ∑ i,∑ j,Z.w i*Z.w j*Jsharp2 (Z.x i) (Z.x j)
noncomputable def mark (Z : Site I C) :=
  0.97*secondStock (avg Z) (WAvg Z.w (fun i=>qRate (Z.x i))) (markEll Z.w Z.x) (markLeak Z.w Z.x)
noncomputable def paid (T : ℝ) (Z : Site I C) := sourceSite T (avg Z) (ent Z) (gat Z) (dt Z) (recv Z)+mark Z
def category (k : Tier) (Z : Site I C) : Prop :=
  match k with
  | .first => ent Z≤0.09
  | .ordinaryLow => avg Z≤0.61230 ∧ ent Z∈Icc (0.09:ℝ) 0.295
  | .ordinaryHigh => 0.61230≤avg Z ∧ ent Z∈Icc (0.09:ℝ) 0.295
  | .featureLow => avg Z≤0.61230 ∧ 0.295≤ent Z ∧ 0.158*avg Z≤feat Z
  | .featureHigh => 0.61230≤avg Z ∧ 0.295≤ent Z ∧ 0.158*avg Z≤feat Z
noncomputable def demand (k : Tier) (p : ℝ) : ℝ :=
  (if k=.ordinaryLow then 0.0000040593 else 0) +
  (if k=.featureLow then 0.00001237 else 0) +
  (if k=.ordinaryHigh ∨ k=.featureHigh then 0.00397453*p else 0)

theorem mark_nonneg (Z : Site I C) : 0≤mark Z := by
  unfold mark secondStock
  exact mul_nonneg (by norm_num) (div_nonneg (le_max_left _ _) (by norm_num))

theorem actual_site_exterior_original_classes (Z : Site I C) (k : Tier) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤Z.w i) (hW : ∑ i,Z.w i=1)
    (hx : ∀ i,Z.x i∈Icc (0:ℝ) 1) (hm : 0.61120≤avg Z) (hk : category k Z)
    (hFirst : k=.first→dt Z≤0.192*gat Z)
    (hOrd : k=.ordinaryHigh→dt Z≤0.21576*gat Z) :
    demand k (gat Z)≤paid T Z := by
  have P0 : 0≤gat Z := actualOptimizer_nonneg Z.w Z.x Z.tr hw hW hx
  have M0 : 0≤mark Z := mark_nonneg Z
  cases k with
  | first =>
    have F := actual_first_source_payment_from_debit Z.w Z.x Z.tr T hT hw hW hx hm (hFirst rfl)
    have J0 : 0≤recv Z := sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sharp2_nonneg _ _ (hx i) (hx j))))
    have J := mul_nonneg (by norm_num [a] : (0:ℝ)≤(a:ℝ)) J0
    have B : 0≤0.203888920863*gat Z := mul_nonneg (by norm_num) P0
    change 0.203888920863*gat Z≤sourceSite T (avg Z) (ent Z) (gat Z) (dt Z) 0 at F
    simp [demand]
    unfold sourceSite at F
    unfold paid sourceSite
    linarith only [F,J,B,M0]
  | ordinaryLow =>
    have F := actual_low_ordinary_e2_all_T Z.w Z.x Z.tr T hT hw hW hx ⟨hm,hk.1⟩ hk.2
    simpa [demand,paid,avg,ent,gat,dt,recv,mark] using F.le
  | ordinaryHigh =>
    have F := actual_high_source_payment_from_checked Z.w Z.x Z.tr T 0.61230 0.21576 0.00397453 hT hw hW hx
      (by norm_num) hk.1 (by norm_num [gamma]) FranklV22YZSharpAffineNewDual.original_affine_global
      (hOrd rfl) (by norm_num [sigma,a,gamma,GE,BE])
    simpa [demand,paid,avg,ent,gat,dt,recv] using F.trans (le_add_of_nonneg_right M0)
  | featureLow =>
    have F := original_feature_paid Z.w Z.x Z.tr T hT hw hW hx hm
      ((by norm_num : (0.09:ℝ)≤0.295).trans hk.2.1) hk.2.2
    have G : (0.00001237:ℝ)≤0.0000228 := by norm_num
    exact (by simpa [demand,paid,avg,ent,gat,dt,recv] using
      (G.trans F.le).trans (le_add_of_nonneg_right M0))
  | featureHigh =>
    have F := original_feature_high_paid Z.w Z.x Z.tr T hT hw hW hx hk.1 hk.2.2
    have H := mul_le_mul_of_nonneg_right (by norm_num : (0.00397453:ℝ)≤0.02875) P0
    simpa [demand,paid,avg,ent,gat,dt,recv] using (H.trans F).trans (le_add_of_nonneg_right M0)

theorem demand_sum_original_coefficients {J : Type*} [Fintype J] (k : J→Tier) (P : J→ℝ) :
    (∑ i,demand (k i) (P i))=
      0.0000040593*(((univ : Finset J).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset J).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.00397453*(∑ i∈(univ : Finset J).filter (fun i=>k i=.ordinaryHigh ∨ k i=.featureHigh),P i) := by
  classical
  have L (m : J→Prop) [DecidablePred m] (c : ℝ) :
      (∑ i,if m i then c else 0)=c*(((univ : Finset J).filter m).card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have R (m : J→Prop) [DecidablePred m] (c : ℝ) :
      (∑ i,if m i then c*P i else 0)=c*(∑ i∈(univ : Finset J).filter m,P i) := by
    rw [←sum_filter,mul_sum]
  simp only [demand,sum_add_distrib,L,R]

theorem actual_exterior_original_count_sum {J : Type*} [Fintype J]
    (Z : J→Site I C) (k : J→Tier) (T : ℝ) (hT : 9.55≤T)
    (hw : ∀ j i,0≤(Z j).w i) (hW : ∀ j,∑ i,(Z j).w i=1)
    (hx : ∀ j i,(Z j).x i∈Icc (0:ℝ) 1) (hm : ∀ j,0.61120≤avg (Z j))
    (hk : ∀ j,category (k j) (Z j))
    (hFirst : ∀ j,k j=.first→dt (Z j)≤0.192*gat (Z j))
    (hOrd : ∀ j,k j=.ordinaryHigh→dt (Z j)≤0.21576*gat (Z j)) :
      0.0000040593*(((univ : Finset J).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset J).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.00397453*(∑ i∈(univ : Finset J).filter (fun i=>k i=.ordinaryHigh ∨ k i=.featureHigh),gat (Z i))
      ≤∑ i,paid T (Z i) := by
  classical
  rw [←demand_sum_original_coefficients]
  exact sum_le_sum (fun j _=>actual_site_exterior_original_classes (Z j) (k j) T hT
    (hw j) (hW j) (hx j) (hm j) (hk j) (hFirst j) (hOrd j))
#print axioms actual_exterior_original_count_sum
end FranklV22YZExteriorOriginalFourClasses
