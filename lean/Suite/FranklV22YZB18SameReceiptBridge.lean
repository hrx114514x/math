import Suite.FranklV22YZB19PhysicalJensen
import Suite.FranklV22YZB18ReceiverB47
import Suite.FranklV22YZLateS30RawDeterministicReceipt

namespace FranklV22YZB18SameReceiptBridge
open Real Set Finset
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30LiteralPrefix (commonMass commonLaw)
open FranklV22YZLateB18CountInterface (avg edge)
open FranklV22YZB18ReceiverB47 (recAvg recAvg_const recAvg_sub sourceCountOne)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (W M)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB18CalibratedCountEndpoints (ellAt)
open FranklV22YZEarlyCountCurvature (KL)

variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]

noncomputable def pairLaw (v : C→ℝ) (w : C→I→ℝ) (s : (C×I)×(C×I)) :=
  flatMass v w s.1*flatMass v w s.2

theorem pairLaw_total {v : C→ℝ} {w : C→I→ℝ}
    (N : ∑ p,flatMass v w p=1) : ∑ s,pairLaw v w s=1 := by
  unfold pairLaw
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,N,mul_one]
  exact N

theorem same_receipt_normalization
    (v : C→ℝ) (w : C→I→ℝ) (receipt : (C×I)→(C×I)→J) (d : C×I)
    (V : ∀ c,0≤v c) (U : ∀ c i,0≤w c i) :
    let R := receiverOfReceipt v w receipt d V U
    let rmap := fun s : (C×I)×(C×I)=>receipt s.1 s.2
    R.weights=commonMass (pairLaw v w) rmap ∧
    ∀ j p q,R.cell j p q=commonLaw (pairLaw v w) rmap (d,d) j (p,q) := by
  classical
  let R := receiverOfReceipt v w receipt d V U
  let rmap := fun s : (C×I)×(C×I)=>receipt s.1 s.2
  have E : receiptMass v w receipt=commonMass (pairLaw v w) rmap := by
    funext j
    unfold receiptMass commonMass
    conv_rhs => rw [Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  change receiptMass v w receipt=commonMass (pairLaw v w) rmap ∧ _
  refine ⟨E,?_⟩
  intro j p q
  change receiptCondition v w receipt d j p q=commonLaw (pairLaw v w) rmap (d,d) j (p,q)
  unfold receiptCondition commonLaw
  rw [E]
  by_cases Z : commonMass (pairLaw v w) rmap j=0
  · rw [if_pos Z,if_pos Z]
    by_cases P : p=d <;> by_cases Q : q=d <;> simp [P,Q]
  · rw [if_neg Z,if_neg Z]
    rfl

theorem same_receipt_avg {v : C→ℝ} {w : C→I→ℝ}
    (receipt : (C×I)→(C×I)→J) (d : C×I) (V : ∀ c,0≤v c) (U : ∀ c i,0≤w c i)
    (f : (C×I)→(C×I)→ℝ) (j : J) :
    let R := receiverOfReceipt v w receipt d V U
    let rmap := fun s : (C×I)×(C×I)=>receipt s.1 s.2
    recAvg R f j=avg (commonLaw (pairLaw v w) rmap (d,d) j) (fun s=>f s.1 s.2) := by
  dsimp only
  unfold avg recAvg
  conv_rhs => rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  rw [(same_receipt_normalization v w receipt d V U).2 j p q]

theorem actual_count_one_at_same_receipt {v : C→ℝ} {w : C→I→ℝ}
    (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (j : J) :
    sourceCountOne R z j =
      recAvg R (fun p q=>flatRate z p+flatRate z q-2*pairOm z p q) j := by
  have E : (fun p q=>flatRate z p+flatRate z q-2*pairOm z p q) =
      (fun p q=>1-pairOm z p q-(1-flatRate z p)*(1-flatRate z q)) := by
    funext p q
    unfold pairOm
    ring
  rw [E,recAvg_sub,recAvg_sub,recAvg_const]
  rfl

/-- Direct original B.10 reserve at the same concrete count receipt used in raw
B.5/B.47. No rewriting the joint law to a chosen comparison experiment. -/
theorem actual_same_raw_count_receipt_reserve
    (v : C→ℝ) (w z : C→I→ℝ) (receipt : (C×I)→(C×I)→J) (d : C×I)
    (V0 : ∀ c,0≤v c) (W0 : ∀ c i,0≤w c i) (N : ∑ p,flatMass v w p=1)
    (Z : ∀ p,flatRate z p∈Icc (0:ℝ) 1) (m q : ℝ)
    (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) :
    let R := receiverOfReceipt v w receipt d V0 W0
    let b := recOm R z
    let t := sourceCountOne R z
    let ell := ellAt m q
    ∃ τ : J→ℝ, (∀ j,τ j∈Icc (edge (b j)) (1-b j) ∧ W ell (b j) (τ j)=φ ell (b j)) ∧
      8.14*histGK R z+2*Da*avg R.weights (fun j=>(t j-τ j)^2/(1-b j)) ≤
      M*histGK R z+
      (avg R.weights (fun j=>W ell (b j) (t j))-
        avg (pairLaw v w) (fun s=>φ ell (pairOm z s.1 s.2))) := by
  dsimp only
  let R := receiverOfReceipt v w receipt d V0 W0
  let rmap := fun s : (C×I)×(C×I)=>receipt s.1 s.2
  let a := commonLaw (pairLaw v w) rmap (d,d)
  have HP (s : (C×I)×(C×I)) : 0≤pairLaw v w s :=
    mul_nonneg (mul_nonneg (V0 s.1.1) (W0 s.1.1 s.1.2)) (mul_nonneg (V0 s.2.1) (W0 s.2.1 s.2.2))
  have B : (fun j=>avg (a j) (fun s=>flatRate z s.1*flatRate z s.2))=recOm R z := by
    funext j
    exact (same_receipt_avg receipt d V0 W0 (pairOm z) j).symm
  have T : (fun j=>avg (a j) (fun s=>flatRate z s.1+flatRate z s.2-2*(flatRate z s.1*flatRate z s.2))) =
      sourceCountOne R z := by
    funext j
    rw [actual_count_one_at_same_receipt]
    exact (same_receipt_avg receipt d V0 W0 (fun p q=>flatRate z p+flatRate z q-2*pairOm z p q) j).symm
  have Wt : commonMass (pairLaw v w) rmap=R.weights := (same_receipt_normalization v w receipt d V0 W0).1.symm
  have G : (avg R.weights (fun j=>avg (a j) (fun s=>KL (pairOm z s.1 s.2) (recOm R z j)))) = histGK R z := by
    unfold avg
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (same_receipt_avg receipt d V0 W0 (fun p q=>KL (pairOm z p q) (recOm R z j)) j).symm
  have H := FranklV22YZB19PhysicalJensen.actual_original_calibrated_full_count_reserve
    (pairLaw v w) rmap (d,d) (fun s=>flatRate z s.1) (fun s=>flatRate z s.2) HP (pairLaw_total N)
    (fun s=>Z s.1) (fun s=>Z s.2) m q HM HQ
  dsimp only at H
  change ∃ τ : J→ℝ, _ at H
  -- Make the two conditional functions syntactically visible before transport.
  let bb := fun j=>avg (a j) (fun s=>flatRate z s.1*flatRate z s.2)
  let tt := fun j=>avg (a j) (fun s=>flatRate z s.1+flatRate z s.2-2*(flatRate z s.1*flatRate z s.2))
  let gg := fun j=>avg (a j) (fun s=>KL (pairOm z s.1 s.2) (bb j))
  let ell := ellAt m q
  change ∃ τ : J→ℝ,
    (∀ j,τ j∈Icc (edge (bb j)) (1-bb j) ∧ W ell (bb j) (τ j)=φ ell (bb j)) ∧
    8.14*avg (commonMass (pairLaw v w) rmap) gg+2*Da*
      avg (commonMass (pairLaw v w) rmap) (fun j=>(tt j-τ j)^2/(1-bb j)) ≤
    M*avg (commonMass (pairLaw v w) rmap) gg+
      (avg (commonMass (pairLaw v w) rmap) (fun j=>W ell (bb j) (tt j))-
        avg (pairLaw v w) (fun s=>φ ell (pairOm z s.1 s.2))) at H
  have BG : bb=recOm R z := B
  have TG : tt=sourceCountOne R z := T
  have GG : avg (commonMass (pairLaw v w) rmap) gg=histGK R z := by
    unfold gg
    rw [BG,Wt,G]
  rw [GG,BG,TG,Wt] at H
  exact H

end FranklV22YZB18SameReceiptBridge
#print axioms FranklV22YZB18SameReceiptBridge.actual_same_raw_count_receipt_reserve
