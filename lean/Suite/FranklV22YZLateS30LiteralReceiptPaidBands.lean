import Suite.FranklV22YZLateS30OriginalPaidVerifiedBands
import Suite.FranklV22YZLateS30RawDeterministicReceipt
import Suite.FranklV22YZLateS30RawPayments

namespace FranklV22YZLateS30LiteralReceiptPaidBands
open Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30RawPayments
open FranklV22YZLateS30OriginalPaidVerifiedBands
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCoarsen (conditionalEntropy)

noncomputable def literalIndependentPayment {C I J : Type*}
    [Fintype C] [Fintype I] [Fintype J]
    {v : C→ℝ} {w : C→I→ℝ} (R : ReceiverFiber (J:=J) v w)
    (z : C→I→ℝ) (native : J→ℝ) : ℝ :=
  bernReceipt R.weights (recOm R z) native

noncomputable def literalCommonPayment {Ω G H : Type*}
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (S : Finset Ω) (mass : Ω→ℝ) (bit : Ω→Bool) (refined : Ω→H) (forget : H→G) : ℝ :=
  conditionalEntropy S mass bit (forget ∘ refined)-conditionalEntropy S mass bit refined

/-- A literal deterministic receiver, supported per-receipt native law,
finite coarse/refined common entropy and pooled conditional KL suffice
for the actual B.18 paid score on the verified .001 bands. This does not
identify arbitrary input forecasts with the specific physical experiment. -/
theorem actual_score_from_literal_receipt_and_payments
    {K C I J Ω G H A B : Type*} [Fintype K] [Fintype C] [Fintype I] [Fintype J]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] [Fintype A] [Fintype B]
    (Λ : K→ℝ) (v : K→C→ℝ) (w z : K→C→I→ℝ) (q : K→ℝ)
    (receipt : K→(C×I)→(C×I)→J) (defaultWord : C×I)
    (m : ℝ)
    (M : 0.6112≤m) (MU : m<1)
    (N0 : ∀ b,0≤Λ b) (N1 : ∑ b,Λ b=1)
    (V0 : ∀ b j,0≤v b j) (V1 : ∀ b,∑ j,v b j=1)
    (W0 : ∀ b j i,0≤w b j i) (W1 : ∀ b j,∑ i,w b j i=1)
    (Z : ∀ b j i,z b j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∀ b,∑ j,v b j*(∑ i,w b j i*z b j i)=m)
    (Fit : ∀ b,∑ j,v b j*(∑ i,w b j i*bitEntropy (z b j i))=m*A0 (q b))
    (Band : ∀ b,verifiedPaidBand m (q b)) (E : ∀ b,(0.295:ℝ)≤m*A0 (q b))
    (native : K→J→ℝ)
    (Native : ∀ b j, 0<receiptMass (v b) (w b) (receipt b) j →
      native b j∈Set.Icc (0:ℝ) 1 ∧
      bernSupport (recOm (receiverOfReceipt (v b) (w b) (receipt b) defaultWord (V0 b) (W0 b)) (z b) j)
        (native b j))
    (Ωcut : K→Finset Ω) (μcut : K→Ω→ℝ)
    (Bcut : K→Ω→Bool) (refined : K→Ω→H) (forget : K→H→G)
    (Mass0 : ∀ b ω,ω∈Ωcut b→0≤μcut b ω)
    (ρ : A→ℝ) (posterior prior : A→B→ℝ)
    (R0 : ∀ a,0≤ρ a)
    (PN : ∀ a j,0≤posterior a j) (QN : ∀ a j,0≤prior a j)
    (P1 : ∀ a,∑ j,posterior a j=1) (Q1 : ∀ a,∑ j,prior a j=1)
    (Support : ∀ a j,0<ρ a→0<posterior a j→0<prior a j) :
    let R := fun b=>receiverOfReceipt (v b) (w b) (receipt b) defaultWord (V0 b) (W0 b)
    0<lateScore m (∑ b,Λ b*historyVar (v b) (w b) (z b) m)
      (∑ b,Λ b*cutDelta (R b) (z b) m)
      (∑ b,Λ b*historyHinge (v b) (w b) (z b))
      (∑ b,Λ b*literalIndependentPayment (R b) (z b) (native b))
      (∑ b,Λ b*literalCommonPayment (Ωcut b) (μcut b) (Bcut b) (refined b) (forget b))
      (countReceiptInfo ρ posterior prior)+0.00145 := by
  dsimp only
  let R := fun b=>receiverOfReceipt (v b) (w b) (receipt b) defaultWord (V0 b) (W0 b)
  have I (b : K) : 0≤literalIndependentPayment (R b) (z b) (native b) :=
    actual_independent_prefix_receipt_nonnegative (R b) (z b) (native b) (Z b) (Native b)
  have C (b : K) : 0≤literalCommonPayment (Ωcut b) (μcut b) (Bcut b) (refined b) (forget b) :=
    actual_common_receiver_gain_nonnegative (Ωcut b) (μcut b) (Mass0 b) (Bcut b) (refined b) (forget b)
  have P : 0≤countReceiptInfo ρ posterior prior :=
    countReceiptInfo_nonnegative ρ posterior prior R0 PN QN P1 Q1 Support
  exact actual_outer_score_positive_on_verified_bands Λ v w z q R m
    (fun b=>literalIndependentPayment (R b) (z b) (native b))
    (fun b=>literalCommonPayment (Ωcut b) (μcut b) (Bcut b) (refined b) (forget b))
    (countReceiptInfo ρ posterior prior) M MU N0 N1 V0 V1 W0 W1 Z Mean Fit Band E I C P

end FranklV22YZLateS30LiteralReceiptPaidBands
#print axioms FranklV22YZLateS30LiteralReceiptPaidBands.actual_score_from_literal_receipt_and_payments
