import Suite.FranklV22YZLateS30RawAccount
import Suite.FranklV22YZLateRankAllActual

namespace FranklV22YZLateS30RawAccount
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyCountSlope (kernel)
open FranklV10MaskedKLDefect (bernKL)
open FranklV10MaskedKLSum (mean_kl_entropy_gap)

section ReceiverMI
variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J] {v : C→ℝ} {w : C→I→ℝ}

noncomputable def poolPrediction (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (a : ℝ) (j : J) :=
  1-(∑ q,∑ p,R.cell j p q*kernel a (flatRate z p) (flatRate z q))

theorem receiver_product_expectation (R : ReceiverFiber (J:=J) v w) (f : C×I→C×I→ℝ) :
    (∑ j,R.weights j*(∑ q,∑ p,R.cell j p q*f p q))=
      ∑ q,flatMass v w q*(∑ p,flatMass v w p*f p q) := by
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [←Finset.sum_mul,R.product_marginal]
  ring

theorem actual_pool_receiver_is_entropy_information (R : ReceiverFiber (J:=J) v w)
    (z : C→I→ℝ) (a m : ℝ) (M0 : 0<m)
    (hv : ∑ j,v j=1) (hw : ∀ j,∑ i,w j i=1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m) :
    poolCrossEntropy R z a m=
      bitEntropy (FranklV22YZLateBinomialEndpoints.w a m)-
        ∑ j,R.weights j*bitEntropy (poolPrediction R z a j) := by
  let μ := flatMass v w
  let x := flatRate z
  have P : ∑ p,μ p=1 := by
    simp_rw [μ,Fintype.sum_prod_type,flatMass,←Finset.mul_sum,hw,mul_one]
    exact hv
  have Me : ∑ p,μ p*x p=m := by
    simp_rw [μ,x,Fintype.sum_prod_type,flatMass,flatRate,mul_assoc,←Finset.mul_sum]
    exact hm
  have N := receiver_product_expectation R (fun _ _=>1)
  change (∑ j,R.weights j*(∑ q,∑ p,R.cell j p q*1))=∑ q,μ q*(∑ p,μ p*1) at N
  have V1 : (∑ j,R.weights j)=1 := by
    simpa only [mul_one,R.cell_normalized,P] using N
  have K (p q : C×I) :
      μ p*kernel a (x p) (x q)=
      ((1-2*a)*x q)*(μ p*x p)+a*(μ p*x p)+(a*x q)*μ p := by
    unfold kernel
    ring
  have Inner (q : C×I) :
      (∑ p,μ p*kernel a (x p) (x q))=((1-2*a)*m+a)*x q+a*m := by
    simp_rw [K,Finset.sum_add_distrib,←Finset.mul_sum,Me,P,mul_one]
    ring
  have Out := receiver_product_expectation R (fun p q=>kernel a (x p) (x q))
  change _=∑ q,μ q*(∑ p,μ p*kernel a (x p) (x q)) at Out
  have U : (∑ j,R.weights j*(∑ q,∑ p,R.cell j p q*kernel a (x p) (x q)))=
      ((1-2*a)*m+a)*m+a*m := by
    rw [Out]
    simp_rw [Inner,mul_add,show ∀ q,μ q*(((1-2*a)*m+a)*x q)=(((1-2*a)*m+a)*(μ q*x q)) by
      intro q; ring]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Me,P,one_mul]
  have Om : (∑ j,R.weights j*poolPrediction R z a j)=FranklV22YZLateBinomialEndpoints.w a m := by
    unfold poolPrediction
    change (∑ j,R.weights j*(1-∑ q,∑ p,R.cell j p q*kernel a (x p) (x q)))=_
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,V1,U]
    unfold FranklV22YZLateBinomialEndpoints.w FranklV22YZLateBinomialEndpoints.bg
      FranklV22YZLateBinomialEndpoints.τ
    have M : 1+m≠0 := by linarith only [M0]
    field_simp [M] <;> ring
  have Eq (u b : ℝ) : KL u b=bernKL b u := by
    unfold KL bernKL bitEntropy FranklV10Coupling.entropyTerm
    ring
  simpa only [poolCrossEntropy,poolPrediction,Eq] using
    mean_kl_entropy_gap Finset.univ R.weights (poolPrediction R z a) V1 Om

end ReceiverMI
end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.actual_pool_receiver_is_entropy_information

namespace FranklV22YZLateS30RawAccount
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateRankMeanMonotone (normRank ms)
open FranklV22YZLateRankAllActual (original_B5_rank_conjugate_all_actual_means)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)

noncomputable def rawR (m y : ℝ) :=
  bitEntropy (sourceθ*m+originalR*y)-sourceθ*bitEntropy m-originalR*bitEntropy y
noncomputable def rawJ (m ζ : ℝ) :=
  rawR m (m*m+ζ)-rawR m (m*m)+originalR*originalK*ζ

theorem literal_J_over_r (m ζ : ℝ) :
    normRank sourceθ sourceS ζ m=rawJ m ζ/originalR := by
  unfold rawJ rawR normRank ms originalK originalR
  change
    (bitEntropy (sourceθ*m+(1-sourceθ)*(m^2+ζ))-
      bitEntropy (sourceθ*m+(1-sourceθ)*(m^2+0)))/(1-sourceθ)-
      (bitEntropy (m^2+ζ)-bitEntropy (m^2+0))-
      (entropySlope (sourceθ*sourceS+(1-sourceθ)*(sourceS^2+0))-
        entropySlope (sourceS^2+0))*ζ = _
  simp only [add_zero,pow_two]
  field_simp [show 1-sourceθ≠0 by norm_num [sourceθ,sourceS]] <;> ring

/-- The actual late score at a public cut after aggregating Delta, the
hinge, the independent receiver loss, the late mask KL and the pooled
receipts. The rank is the exact adjusted j_theta/r, not a free scalar. -/
noncomputable def lateScore (m ζ Δmean hingeMean recvMean maskMean pooled : ℝ) :=
  Δmean-(sourceθ/originalR)*0.50*hingeMean+
    originalB*recvMean+originalL*maskMean+originalL*normRank sourceθ sourceS ζ m+pooled

noncomputable def allocation (c g recvMean maskMean pooled : ℝ) :=
  c*(g+recvMean)+(originalB-c)*recvMean+originalL*maskMean+pooled

noncomputable def rankPlus (m ζ ds : ℝ) :=
  originalL*(normRank sourceθ sourceS ζ m-0.014*ζ+ds)

/-- Exact Appendix B.5 (B.18), written with arbitrary allowance and
the same rank-conjugate value in K-plus and the reference debit.
They cancel algebraically; the strict paid bound below instead uses
the already verified pointwise rank conjugate envelope. -/
theorem literal_B18_accounting
    (c allowance ds m ζ Δmean hingeMean g recvMean maskMean pooled : ℝ) :
    lateScore m ζ Δmean hingeMean recvMean maskMean pooled =
      (Δmean+originalL*0.014*ζ+allowance-(sourceθ/originalR)*0.50*hingeMean-c*g)+
      rankPlus m ζ ds-(allowance+originalL*ds)+allocation c g recvMean maskMean pooled := by
  unfold lateScore rankPlus allocation
  ring

theorem actual_rank_cost_lt {m ζ : ℝ} (M : 0.6112≤m) (MU : m<1)
    (Z0 : 0≤ζ) (Z1 : ζ≤m*(1-m)) :
    originalL*(0.014*ζ-normRank sourceθ sourceS ζ m)<0.00009 := by
  have E : sourceθ=FranklV22YZLateRankAllActual.θ := by
    change ((1/2:ℝ)-0.61120*0.61120)/(0.61120-0.61120*0.61120)-0.014 =
      ((1/2:ℝ)-0.6112*0.6112)/(0.6112-0.6112*0.6112)-0.014
    norm_num
  have S : sourceS=(0.6112:ℝ) := by norm_num [sourceS]
  have L : originalL=(2.12392:ℝ) := by norm_num [originalL,sourceT,sourceΓ,sourceS]
  rw [E,L,S]
  exact original_B5_rank_conjugate_all_actual_means M MU Z0 Z1

theorem actual_late_shift_positive {allowance m ζ Δmean hingeMean g recvMean maskMean pooled : ℝ}
    (A : allowance≤0.00136) (M : 0.6112≤m) (MU : m<1) (Z0 : 0≤ζ) (Z1 : ζ≤m*(1-m))
    (Core : 0 ≤ Δmean+originalL*0.014*ζ+allowance-(sourceθ/originalR)*0.50*hingeMean-originalB*g)
    (G0 : 0≤g) (R0 : 0≤recvMean) (K0 : 0≤maskMean) (P0 : 0≤pooled) :
    0<lateScore m ζ Δmean hingeMean recvMean maskMean pooled+0.00145 := by
  have rK := actual_rank_cost_lt M MU Z0 Z1
  have B0 : 0≤originalB := by norm_num [originalB,sourceT,sourceν,sourceΓ,sourceS]
  have L0 : 0≤originalL := by norm_num [originalL,sourceT,sourceΓ,sourceS]
  have Q : 0≤allocation originalB g recvMean maskMean pooled := by
    unfold allocation
    rw [sub_self,zero_mul,add_zero]
    exact add_nonneg (add_nonneg (mul_nonneg B0 (add_nonneg G0 R0)) (mul_nonneg L0 K0)) P0
  rw [literal_B18_accounting originalB allowance 0 m ζ Δmean hingeMean g recvMean maskMean pooled]
  unfold rankPlus
  simp only [mul_zero,add_zero]
  nlinarith only [Core,rK,Q,A]

end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.literal_J_over_r
#print axioms FranklV22YZLateS30RawAccount.actual_late_shift_positive

namespace FranklV22YZLateS30RawAccount
open Real Set Finset
open scoped BigOperators
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)

theorem actual_common_variance_bounds {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m : ℝ)
    (V0 : ∀ j,0≤v j) (V1 : ∑ j,v j=1)
    (W0 : ∀ j i,0≤w j i) (W1 : ∀ j,∑ i,w j i=1)
    (Z : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (M : ∑ j,v j*(∑ i,w j i*z j i)=m) :
    historyVar v w z m∈Set.Icc (0:ℝ) (m*(1-m)) := by
  have B (j : C) : oneMean w z j∈Set.Icc (0:ℝ) 1 := by
    unfold oneMean
    refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (W0 j i) (Z j i).1),?_⟩
    calc
      _ ≤ ∑ i,w j i := Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (W0 j i) (Z j i).2
      _ = 1 := W1 j
  have EM : ∑ j,v j*oneMean w z j=m := M
  have Q : (∑ j,v j*(oneMean w z j-m)^2)=historyVar v w z m := by
    unfold historyVar
    calc
      _ = ∑ j, (v j*(oneMean w z j)^2-2*m*(v j*oneMean w z j)+m^2*v j) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,EM,V1,mul_one]
        ring
  refine ⟨?_,?_⟩
  · rw [←Q]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (V0 i) (sq_nonneg _))
  · have P (j : C) : (oneMean w z j)^2≤oneMean w z j := by
      rw [pow_two]
      exact mul_le_of_le_one_right (B j).1 (B j).2
    have H : (∑ j,v j*(oneMean w z j)^2)≤m := by
      rw [←EM]
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (P i) (V0 i))
    unfold historyVar
    nlinarith only [H]

noncomputable def cutDelta {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
    {v : C→ℝ} {w : C→I→ℝ} (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (m : ℝ) :=
  delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
    (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m)

/-- The original B.5 paid outer cut, with the receiver history explicitly
represented at each unresolved mask. The three nonnegative receiving/KL
contributions remain explicit data, as does the already verified local
positive lower on the labelled predictor. -/
theorem original_outer_late_score_positive
    {K C I J : Type*} [Fintype K] [Fintype C] [Fintype I] [Fintype J]
    (r : Row) (Λ : K→ℝ) (v : K→C→ℝ) (w z : K→C→I→ℝ)
    (R : ∀ b,ReceiverFiber (J:=J) (v b) (w b))
    (m : ℝ) (recv mask : K→ℝ) (pooled : ℝ)
    (M : 0.6112≤m) (MU : m<1) (A : (r.allowance:ℝ)≤0.00136)
    (N0 : ∀ b,0≤Λ b) (N1 : ∑ b,Λ b=1)
    (V0 : ∀ b j,0≤v b j) (V1 : ∀ b,∑ j,v b j=1)
    (W0 : ∀ b j i,0≤w b j i) (W1 : ∀ b j,∑ i,w b j i=1)
    (Z : ∀ b j i,z b j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∀ b,∑ j,v b j*(∑ i,w b j i*z b j i)=m)
    (RV : ∀ b,0≤recv b) (Mask : ∀ b,0≤mask b) (Pool : 0≤pooled)
    (Paid : ∀ b,0≤labelledLower r (v b) (w b) (z b) m) :
    0<lateScore m (∑ b,Λ b*historyVar (v b) (w b) (z b) m)
      (∑ b,Λ b*cutDelta (R b) (z b) m)
      (∑ b,Λ b*historyHinge (v b) (w b) (z b))
      (∑ b,Λ b*recv b) (∑ b,Λ b*mask b) pooled+0.00145 := by
  have V (b : K) := actual_common_variance_bounds (v b) (w b) (z b) m
    (V0 b) (V1 b) (W0 b) (W1 b) (Z b) (Mean b)
  have Z0 : 0≤∑ b,Λ b*historyVar (v b) (w b) (z b) m :=
    Finset.sum_nonneg (fun b _=>mul_nonneg (N0 b) (V b).1)
  have Z1 : (∑ b,Λ b*historyVar (v b) (w b) (z b) m)≤m*(1-m) := by
    calc
      _ ≤ ∑ b,Λ b*(m*(1-m)) :=
        Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (V b).2 (N0 b))
      _ = _ := by rw [←Finset.sum_mul,N1,one_mul]
  have G0 : 0≤∑ b,Λ b*histGK (R b) (z b) := Finset.sum_nonneg
    (fun b _=>mul_nonneg (N0 b) (actual_receiver_mixed_loss
      (R b) (z b) m M MU (V1 b) (W1 b) (Z b) (Mean b)).2.1)
  have CP (b : K) : 0≤rawLabelledCore (r.allowance:ℝ) (R b) (z b) m := by
    have U := (Paid b).trans
      (original_labelledLower_le_raw_core r (R b) (z b) m M MU (V1 b) (W1 b) (Z b) (Mean b))
    simpa only [zero_mul] using (le_div_iff₀ (by norm_num [sourceT] : 0<sourceT)).mp U
  have CA : 0≤∑ b,Λ b*rawLabelledCore (r.allowance:ℝ) (R b) (z b) m :=
    Finset.sum_nonneg (fun b _=>mul_nonneg (N0 b) (CP b))
  have Exact : (∑ b,Λ b*rawLabelledCore (r.allowance:ℝ) (R b) (z b) m)=
      (∑ b,Λ b*cutDelta (R b) (z b) m)+
      originalL*0.014*(∑ b,Λ b*historyVar (v b) (w b) (z b) m)+(r.allowance:ℝ)-
      (sourceθ/originalR)*0.50*(∑ b,Λ b*historyHinge (v b) (w b) (z b))-
      originalB*(∑ b,Λ b*histGK (R b) (z b)) := by
    calc
      _ = ∑ b, (Λ b*cutDelta (R b) (z b) m+
          (originalL*0.014)*(Λ b*historyVar (v b) (w b) (z b) m)+
          (r.allowance:ℝ)*Λ b-
          ((sourceθ/originalR)*0.50)*(Λ b*historyHinge (v b) (w b) (z b))-
          originalB*(Λ b*histGK (R b) (z b))) := by
        apply Finset.sum_congr rfl
        intro b _
        unfold rawLabelledCore core cutDelta
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,N1,mul_one]
  rw [Exact] at CA
  exact actual_late_shift_positive A M MU Z0 Z1 CA G0
    (Finset.sum_nonneg (fun b _=>mul_nonneg (N0 b) (RV b)))
    (Finset.sum_nonneg (fun b _=>mul_nonneg (N0 b) (Mask b))) Pool

end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.actual_common_variance_bounds
#print axioms FranklV22YZLateS30RawAccount.original_outer_late_score_positive
