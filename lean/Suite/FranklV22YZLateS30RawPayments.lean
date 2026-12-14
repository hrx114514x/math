import Suite.FranklV22YZLateS30RawAccount
import Suite.FranklV10MaskedCoarsen

namespace FranklV22YZLateS30RawPayments
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyOrientationVariational (KL_nonneg_exact)
open FranklV10MaskedCoarsen (conditionalEntropy conditional_entropy_coarsen)

def bernSupport (p q : ℝ) : Prop := (0<p → 0<q) ∧ (p<1 → q<1)

/-- Legitimate boundary references are allowed only when the omitted
or present branch has the same physical support. -/
theorem supported_binary_KL_nonnegative {p q : ℝ}
    (P : p∈Set.Icc (0:ℝ) 1) (Q : q∈Set.Icc (0:ℝ) 1) (S : bernSupport p q) :
    0≤KL p q := by
  rcases eq_or_lt_of_le Q.1 with hq|hq
  · have hp : p=0 := by
      apply le_antisymm _ P.1
      exact le_of_not_gt (fun h=>ne_of_lt (S.1 h) hq)
    rw [hp,←hq]
    simp [KL]
  · rcases eq_or_lt_of_le Q.2 with hq1|hq1
    · have hp : p=1 := by
        apply le_antisymm P.2
        exact le_of_not_gt (fun h=>ne_of_lt (S.2 h) hq1)
      rw [hp,hq1]
      simp [KL]
    · exact KL_nonneg_exact ⟨hq,hq1⟩ P

noncomputable def bernReceipt [Fintype A] (ρ p q : A→ℝ) :=
  ∑ a,ρ a*KL (p a) (q a)

theorem bernReceipt_nonnegative {A : Type*} [Fintype A] (ρ p q : A→ℝ)
    (R0 : ∀ a,0≤ρ a)
    (S : ∀ a,0<ρ a → p a∈Set.Icc (0:ℝ) 1 ∧ q a∈Set.Icc (0:ℝ) 1 ∧ bernSupport (p a) (q a)) :
    0≤bernReceipt ρ p q := by
  apply Finset.sum_nonneg
  intro a _
  rcases eq_or_lt_of_le (R0 a) with Z|P
  · simp [←Z]
  · obtain ⟨X,Y,H⟩ := S a P
    exact mul_nonneg P.le (supported_binary_KL_nonnegative X Y H)

theorem actual_pair_predictor_legal {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
    {v : C→ℝ} {w : C→I→ℝ} (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ)
    (Z : ∀ c i,z c i∈Set.Icc (0:ℝ) 1) (j : J) :
    recOm R z j∈Set.Icc (0:ℝ) 1 := by
  have H (p q : C×I) : pairOm z p q∈Set.Icc (0:ℝ) 1 := by
    unfold pairOm
    exact ⟨mul_nonneg (Z p.1 p.2).1 (Z q.1 q.2).1,
      (mul_le_of_le_one_right (Z p.1 p.2).1 (Z q.1 q.2).2).trans (Z p.1 p.2).2⟩
  unfold recOm
  refine ⟨Finset.sum_nonneg (fun q _=>Finset.sum_nonneg (fun p _=>
    mul_nonneg (R.cell_nonneg j p q) (H p q).1)),?_⟩
  calc
    _ ≤ ∑ q,∑ p,R.cell j p q := Finset.sum_le_sum fun q _=>Finset.sum_le_sum fun p _=>
      mul_le_of_le_one_right (R.cell_nonneg j p q) (H p q).2
    _ = 1 := R.cell_normalized j

theorem actual_independent_prefix_receipt_nonnegative
    {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
    {v : C→ℝ} {w : C→I→ℝ} (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ)
    (nativeForecast : J→ℝ) (Z : ∀ c i,z c i∈Set.Icc (0:ℝ) 1)
    (S : ∀ j,0<R.weights j → nativeForecast j∈Set.Icc (0:ℝ) 1 ∧
      bernSupport (recOm R z j) (nativeForecast j)) :
    0≤bernReceipt R.weights (recOm R z) nativeForecast := by
  apply bernReceipt_nonnegative _ _ _ R.weight_nonneg
  intro j H
  exact ⟨actual_pair_predictor_legal R z Z j,(S j H).1,(S j H).2⟩

/-- For the pooled refinement of the count-prefix and pool bit, the
conditional information is the average categorical KL of its old and
new count posteriors, with no loss at zero-weight cuts. -/
noncomputable def finiteKL {A : Type*} [Fintype A] (p q : A→ℝ) :=
  ∑ i,p i*(log (p i)-log (q i))

theorem finiteKL_nonnegative {A : Type*} [Fintype A] (p q : A→ℝ)
    (P0 : ∀ i,0≤p i) (Q0 : ∀ i,0≤q i) (P1 : ∑ i,p i=1) (Q1 : ∑ i,q i=1)
    (S : ∀ i,0<p i→0<q i) :
    0≤finiteKL p q := by
  have E (i : A) : p i-q i≤p i*(log (p i)-log (q i)) := by
    rcases eq_or_lt_of_le (P0 i) with Z|P
    · rw [←Z,zero_mul,zero_sub]
      exact neg_nonpos.mpr (Q0 i)
    · have Q := S i P
      have H := log_le_sub_one_of_pos (div_pos Q P)
      rw [log_div Q.ne' P.ne'] at H
      have U := mul_le_mul_of_nonneg_left H P.le
      have N : p i*(q i/p i-1)=q i-p i := by field_simp [P.ne'] <;> ring
      rw [N] at U
      linarith only [U]
  have R := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>E i)
  rw [Finset.sum_sub_distrib,P1,Q1,sub_self] at R
  exact R

noncomputable def countReceiptInfo {A K : Type*} [Fintype A] [Fintype K]
    (ρ : A→ℝ) (fine coarse : A→K→ℝ) := ∑ a,ρ a*finiteKL (fine a) (coarse a)

theorem countReceiptInfo_nonnegative {A K : Type*} [Fintype A] [Fintype K]
    (ρ : A→ℝ) (fine coarse : A→K→ℝ) (R0 : ∀ a,0≤ρ a)
    (P0 : ∀ a k,0≤fine a k) (Q0 : ∀ a k,0≤coarse a k)
    (P1 : ∀ a,∑ k,fine a k=1) (Q1 : ∀ a,∑ k,coarse a k=1)
    (S : ∀ a k,0<ρ a→0<fine a k→0<coarse a k) :
    0≤countReceiptInfo ρ fine coarse := by
  apply Finset.sum_nonneg
  intro a _
  rcases eq_or_lt_of_le (R0 a) with Z|P
  · simp [←Z]
  · exact mul_nonneg P.le (finiteKL_nonnegative (fine a) (coarse a) (P0 a) (Q0 a)
      (P1 a) (Q1 a) (fun k=>S a k P))

/-- The true common-gain term: conditioning on the refined two-arm
history after the already observed common receiver prefix. -/
theorem actual_common_receiver_gain_nonnegative {Ω A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (S : Finset Ω) (mass : Ω→ℝ) (P : ∀ z∈S,0≤mass z)
    (bit : Ω→Bool) (fine : Ω→B) (forget : B→A) :
    0≤conditionalEntropy S mass bit (forget ∘ fine)-conditionalEntropy S mass bit fine :=
  sub_nonneg.mpr (conditional_entropy_coarsen S mass P bit fine forget)

end FranklV22YZLateS30RawPayments
#print axioms FranklV22YZLateS30RawPayments.actual_independent_prefix_receipt_nonnegative
#print axioms FranklV22YZLateS30RawPayments.countReceiptInfo_nonnegative
#print axioms FranklV22YZLateS30RawPayments.actual_common_receiver_gain_nonnegative
