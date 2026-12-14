import Suite.FranklV22YZB18EntropyTowers
import Suite.FranklV22YZB18LiteralIdentity

namespace FranklV22YZB18ReceiverB47
open Finset Set Real
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyCountSlope (kernel)
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZLateS30RawAccount
open FranklV22YZLateB18CountInterface (avg avg_mul avg_sub)
open FranklV22YZB18EntropyTowers

variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
variable {v : C→ℝ} {w : C→I→ℝ}

noncomputable def recAvg (R : ReceiverFiber (J:=J) v w)
    (f : (C×I)→(C×I)→ℝ) (j : J) :=
  ∑ q,∑ p,R.cell j p q*f p q

theorem recAvg_mono (R : ReceiverFiber (J:=J) v w) {f h : (C×I)→(C×I)→ℝ}
    (H : ∀ p q,f p q≤h p q) (j : J) : recAvg R f j≤recAvg R h j :=
  Finset.sum_le_sum fun q _=>Finset.sum_le_sum fun p _=>
    mul_le_mul_of_nonneg_left (H p q) (R.cell_nonneg j p q)

theorem recAvg_const (R : ReceiverFiber (J:=J) v w) (c : ℝ) (j : J) :
    recAvg R (fun _ _=>c) j=c := by
  unfold recAvg
  simp_rw [←Finset.sum_mul]
  rw [R.cell_normalized,one_mul]

theorem recAvg_sub (R : ReceiverFiber (J:=J) v w) (f h : (C×I)→(C×I)→ℝ) (j : J) :
    recAvg R (fun p q=>f p q-h p q) j=recAvg R f j-recAvg R h j := by
  simp [recAvg,mul_sub,Finset.sum_sub_distrib]

theorem recAvg_add (R : ReceiverFiber (J:=J) v w) (f h : (C×I)→(C×I)→ℝ) (j : J) :
    recAvg R (fun p q=>f p q+h p q) j=recAvg R f j+recAvg R h j := by
  simp [recAvg,mul_add,Finset.sum_add_distrib]

theorem recAvg_scale (R : ReceiverFiber (J:=J) v w) (f : (C×I)→(C×I)→ℝ) (d : ℝ) (j : J) :
    recAvg R (fun p q=>d*f p q) j=d*recAvg R f j := by
  simp only [recAvg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

theorem recAvg_Tower (R : ReceiverFiber (J:=J) v w) (f : (C×I)→(C×I)→ℝ) :
    avg R.weights (recAvg R f) =
      ∑ q,∑ p,(flatMass v w p*flatMass v w q)*f p q := by
  unfold avg recAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [←mul_assoc,←Finset.sum_mul,R.product_marginal]

noncomputable def sourceCountOne (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (j : J) :=
  1-recOm R z j-recZero R z j

theorem expected_product (F : C×I→ℝ) :
    (∑ q,∑ p,(flatMass v w p*flatMass v w q)*(F p*F q))=
      (∑ p,flatMass v w p*F p)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem actual_receipt_count_entropy (R : ReceiverFiber (J:=J) v w)
    (z : C→I→ℝ) (m : ℝ) (PM : m∈Ioo (0:ℝ) 1)
    (N : ∑ p,flatMass v w p=1) (E : ∑ p,flatMass v w p*flatRate z p=m)
    (Z : ∀ p,flatRate z p∈Icc (0:ℝ) 1) :
    avg R.weights (sourceCountOne R z)=2*m*(1-m) ∧
    histAlpha R z m=2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m)-
      avg R.weights (fun j=>(1-recOm R z j)*bitEntropy
        (sourceCountOne R z j/(1-recOm R z j))) ∧
    originalF m-originalD R z m =
      0.03*avg R.weights (fun j=>bitEntropy (recOm R z j+(1/4)*sourceCountOne R z j))+
      0.97*avg R.weights (fun j=>bitEntropy (recOm R z j+(1/8)*sourceCountOne R z j))-
      bitEntropy m := by
  have W : ∑ j,R.weights j=1 := by
    calc
      _ = avg R.weights (recAvg R (fun _ _=>1)) := by simp [recAvg_const,avg]
      _ = ∑ q,∑ p,(flatMass v w p*flatMass v w q)*1 := recAvg_Tower R _
      _ = 1 := by
        simpa only [mul_one,N,one_pow] using (expected_product (v:=v) (w:=w) (fun _=>1))
  have Pmean : avg R.weights (recOm R z)=m*m := by
    change avg R.weights (recAvg R (pairOm z))=m*m
    rw [recAvg_Tower,show pairOm z=(fun p q=>flatRate z p*flatRate z q) from rfl,
      expected_product,E,pow_two]
  have Qmean : avg R.weights (recZero R z)=(1-m)^2 := by
    change avg R.weights (recAvg R (fun p q=>(1-flatRate z p)*(1-flatRate z q)))=(1-m)^2
    rw [recAvg_Tower,expected_product]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,N,E]
  have Tmean : avg R.weights (sourceCountOne R z)=2*m*(1-m) := by
    unfold sourceCountOne
    rw [avg_sub,avg_sub,avg_const,W,one_mul,Pmean,Qmean]
    ring
  have Pos (j : J) : 0≤recZero R z j :=
    Finset.sum_nonneg fun q _=>Finset.sum_nonneg fun p _=>
      mul_nonneg (R.cell_nonneg j p q) (mul_nonneg (sub_nonneg.mpr (Z p).2) (sub_nonneg.mpr (Z q).2))
  have Tpos (j : J) : 0≤sourceCountOne R z j := by
    have K := recAvg_mono R (fun p q=>show pairOm z p q+(1-flatRate z p)*(1-flatRate z q)≤1 by
      unfold pairOm
      nlinarith only [mul_nonneg (Z p).1 (sub_nonneg.mpr (Z q).2),
        mul_nonneg (Z q).1 (sub_nonneg.mpr (Z p).2)]) j
    rw [recAvg_add,recAvg_const] at K
    change recOm R z j+recZero R z j≤1 at K
    unfold sourceCountOne
    linarith only [K]
  have Tupper (j : J) : sourceCountOne R z j≤1-recOm R z j := by
    unfold sourceCountOne
    linarith only [Pos j]
  have Pupper (j : J) : recOm R z j≤1 := by
    linarith only [Tpos j,Tupper j]
  obtain ⟨A,D⟩ := original_count_and_pool_entropy_accounts R.weights
    (recOm R z) (sourceCountOne R z) m PM W Pupper (fun j=>⟨Tpos j,Tupper j⟩) Pmean Tmean
  refine ⟨Tmean,?_,?_⟩
  · have H : ∀ j,1-recOm R z j-sourceCountOne R z j=recZero R z j := by
      intro j
      unfold sourceCountOne
      ring
    simpa only [H,avg,histAlpha,sourceρ] using A
  · have pool (r : ℝ) : poolCrossEntropy R z r m =
        avg R.weights (fun j=>KL (recOm R z j+r*sourceCountOne R z j) (m*m+2*r*m*(1-m))) := by
      have k (j : J) : recAvg R (fun p q=>kernel r (flatRate z p) (flatRate z q)) j =
          recOm R z j+r*sourceCountOne R z j := by
        have H : (fun p q=>kernel r (flatRate z p) (flatRate z q)) =
            (fun p q=>pairOm z p q+r*(1-pairOm z p q-(1-flatRate z p)*(1-flatRate z q))) := by
          funext p q
          unfold kernel pairOm
          ring
        rw [H,recAvg_add,recAvg_scale,recAvg_sub,recAvg_sub,recAvg_const]
        rfl
      have ref : FranklV22YZLateBinomialEndpoints.w r m = 1-(m*m+2*r*m*(1-m)) := by
        unfold FranklV22YZLateBinomialEndpoints.w FranklV22YZLateBinomialEndpoints.bg
          FranklV22YZLateBinomialEndpoints.τ
        field_simp [show 1+m≠0 by linarith [PM.1]]
        ring
      unfold poolCrossEntropy avg
      apply Finset.sum_congr rfl
      intro j _
      change R.weights j*KL (1-recAvg R (fun p q=>kernel r (flatRate z p) (flatRate z q)) j)
        (FranklV22YZLateBinomialEndpoints.w r m) = _
      rw [k,ref]
      congr 1
      unfold KL
      ring
    unfold originalD originalF FranklV22YZLateOuterNumerator.physicalF
    dsimp only at D
    rw [pool,pool,D (1/4),D (1/8)]
    ring

/-- B.47 with its entropy-account inputs discharged for the physical receipt.
The scalar fit and kernel-minorant checks do not enter this exact identity. -/
theorem actual_fixed_cut_B47 (R : ReceiverFiber (J:=J) v w)
    (z : C→I→ℝ) (m ell q tplus commonEnvelopeMean ζ recv mask pooled : ℝ)
    (phi : ℝ→ℝ) (PM : m∈Ioo (0:ℝ) 1)
    (N : ∑ p,flatMass v w p=1) (E : ∑ p,flatMass v w p*flatRate z p=m)
    (Z : ∀ p,flatRate z p∈Icc (0:ℝ) 1)
    (Fit : historyE v w z=m*FranklV22YZEarlyTangent.A0 q) :
    let a := fun s : (C×I)×(C×I)=>flatMass v w s.1*flatMass v w s.2
    let p := fun s : (C×I)×(C×I)=>pairOm z s.1 s.2
    lateScore m ζ
      (delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
        (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m))
      (historyHinge v w z) recv mask pooled+0.00145 =
    FranklV22YZB18LiteralIdentity.actualScalar a p phi m ell
      (m*FranklV22YZEarlyTangent.A0 q) tplus commonEnvelopeMean+
    FranklV22YZB18LiteralIdentity.commonSlack m (historyCommonU v w z) (historyVar v w z m)
      (historyHinge v w z) tplus commonEnvelopeMean+
    (originalB*recv+originalL*mask+pooled)+
    originalL*FranklV22YZLateRankMeanMonotone.normRank
      FranklV22YZEarlyRawTransfer.sourceθ FranklV22YZEarlyRawTransfer.sourceS ζ m+
    FranklV22YZB18LiteralIdentity.M*histGK R z+
    (avg R.weights (fun j=>FranklV22YZB18LiteralIdentity.W ell (recOm R z j) (sourceCountOne R z j))-
      avg a (fun s=>phi (p s))) := by
  dsimp only
  let a := fun s : (C×I)×(C×I)=>flatMass v w s.1*flatMass v w s.2
  let p := fun s : (C×I)×(C×I)=>pairOm z s.1 s.2
  have U : avg a (fun s=>bitEntropy (p s))=historyU v w z := by
    unfold avg a p
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ q,∑ p,(flatMass v w p*flatMass v w q)*bitEntropy (pairOm z p q))=historyU v w z
    calc
      _ = ∑ q,flatMass v w q*(∑ p,flatMass v w p*bitEntropy (pairOm z p q)) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _=>by ring
      _ = _ := productU_is_labelledU v w z
  obtain ⟨T,A,D⟩ := actual_receipt_count_entropy R z m PM N E Z
  have H := FranklV22YZB18LiteralIdentity.actual_B47_from_entropy_accounts
    a p R.weights (recOm R z) (sourceCountOne R z) phi m ell (historyE v w z)
    (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z)
    (histAlpha R z m) (histGK R z) (originalD R z m) tplus commonEnvelopeMean ζ recv mask pooled
    T A D
  rw [U] at H
  rw [←Fit]
  exact H

end FranklV22YZB18ReceiverB47
#print axioms FranklV22YZB18ReceiverB47.actual_receipt_count_entropy
#print axioms FranklV22YZB18ReceiverB47.actual_fixed_cut_B47

