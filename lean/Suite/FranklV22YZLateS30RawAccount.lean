import Suite.FranklV22YZLateS30ActualLabelledOuter
import Suite.FranklV22YZLateBinomialActualCells

namespace FranklV22YZLateS30RawAccount
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta physicalOffset beta_exact physicalF)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLatePhysicalBinomialReserve
  (xiMixed actual_reserve_B_admissible)

noncomputable def originalB : ℝ := sourceT+sourceν
noncomputable def originalL : ℝ := sourceT*sourceΓ
noncomputable def originalR : ℝ := 1-sourceθ
noncomputable def originalK : ℝ :=
  entropySlope (sourceS*sourceS)-entropySlope (sourceθ*sourceS+originalR*(sourceS*sourceS))
noncomputable def originalF (m : ℝ) : ℝ := 0.03*physicalF (1/4) m+0.97*physicalF (1/8) m

/-- Raw local quantities: independent pair entropy u, true common-cell
pair entropy uc, and common mean variance vC. -/
noncomputable def baseB (m e u uc vC : ℝ) : ℝ :=
  u-e-referenceDiff + sourceΓ*(rank m-rank sourceS) +
    sourceΓ*(uc-originalK*vC-e-referenceDiff)

noncomputable def poolL (m e u Dpool : ℝ) : ℝ :=
  (2*sourceA-1)*(bitEntropy m-e)-sourceν*(u-e-referenceDiff)+
    originalF sourceS-originalF m+Dpool-sourceA*(bitEntropy (m*m)-u)

noncomputable def delta (m e u uc vC alpha g Dpool : ℝ) : ℝ :=
  sourceT*baseB m e u uc vC - poolL m e u Dpool + sourceA*alpha+(originalB-sourceA)*g

/-- Raw local charged score minus the original B allocation to g^K,
with the desired allowance, before averaging unresolved late cuts. -/
noncomputable def core (allowance m e u uc vC hinge alpha g Dpool : ℝ) : ℝ :=
  delta m e u uc vC alpha g Dpool+originalL*0.014*vC+allowance-
    (sourceθ/originalR)*0.50*hinge-originalB*g

noncomputable def reducedLocal (allowance m e u uc vC hinge : ℝ) : ℝ :=
  indepWeight m*u+sourceΓ*(uc-trueK*vC-trueDelta*hinge)-beta*e-physicalOffset allowance m

private theorem T_pos : 0<sourceT := by norm_num [sourceT]
private theorem G_ne : sourceΓ≠0 := by norm_num [sourceΓ,sourceS]
private theorem R_ne : 1-sourceθ≠0 := by norm_num [sourceθ,sourceS]

private theorem entropy_ge_arm_fraction {a : ℝ} (a0 : 0<a) (a1 : a≤1/2) :
    a*log 2≤bitEntropy a := by
  have C : log a≤-log 2 := by
    have U := log_le_log a0 a1
    have E : log ((1:ℝ)/2) = -log 2 := by rw [one_div,log_inv]
    exact U.trans_eq E
  have N := mul_le_mul_of_nonneg_left C a0.le
  have K : (1-a)*log (1-a)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [a1])
      (log_nonpos (by linarith only [a1]) (by linarith only [a0]))
  rw [bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  linarith only [N,K]

theorem sourceA_above_weighted_trigger : (0.12875:ℝ)≤sourceA := by
  unfold sourceA
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).2
  have Q := entropy_ge_arm_fraction (by norm_num : 0<(1/4:ℝ)) (by norm_num)
  have E := entropy_ge_arm_fraction (by norm_num : 0<(1/8:ℝ)) (by norm_num)
  linarith only [Q,E]

theorem raw_account_exact (allowance m e u uc vC hinge alpha g Dpool : ℝ) :
    core allowance m e u uc vC hinge alpha g Dpool =
      sourceT*reducedLocal allowance m e u uc vC hinge+
      (sourceA-0.12875)*alpha+(xiMixed m-sourceA)*g+
      (xiMixed m*(bitEntropy (m*m)-u-g)+0.12875*alpha-Dpool) := by
  unfold core reducedLocal delta baseB poolL originalB originalL originalR originalF originalK
  unfold indepWeight histPrice physicalOffset trueK trueDelta
  rw [beta_exact]
  unfold originalR
  norm_num [sourceT,sourceΓ,sourceθ,sourceS] <;> ring

theorem raw_account_lower {allowance m e u uc vC hinge alpha g Dpool : ℝ}
    (M : 0.6112≤m) (MU : m<1) (A0 : 0≤alpha) (G0 : 0≤g)
    (loss : Dpool≤xiMixed m*(bitEntropy (m*m)-u-g)+0.12875*alpha) :
    reducedLocal allowance m e u uc vC hinge≤core allowance m e u uc vC hinge alpha g Dpool/sourceT := by
  have B := actual_reserve_B_admissible (B:=originalB) M MU
  have X : 0≤xiMixed m-sourceA := by linarith only [B]
  have H := mul_nonneg (sub_nonneg.mpr sourceA_above_weighted_trigger) A0
  have J := mul_nonneg X G0
  apply (le_div_iff₀ T_pos).2
  rw [raw_account_exact]
  linarith only [H,J,loss]

end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.raw_account_lower

namespace FranklV22YZLateS30RawAccount
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZEarlyCountSlope (kernel)
open FranklV22YZEarlyOrientationSourceProof (sourceρ)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLatePhysicalBinomialReserve (xiMixed)
open FranklV22YZEarlyLowerCompleteAnalytic (actual_cell_information_nonnegative)
open FranklV22YZLateBinomialActualCells (original_S28_mixed_actual_receiver_loss)

noncomputable def flatMass {C I : Type*} (v : C→ℝ) (w : C→I→ℝ) (p : C×I) : ℝ :=
  v p.1*w p.1 p.2
def flatRate {C I : Type*} (z : C→I→ℝ) (p : C×I) : ℝ := z p.1 p.2

/-- The true original two-arm receipt, represented by its conditional
weights on the two original one-arm history/rate labels. The product
identity is the exact unconditional independent law. No arbitrary
scalar receiver information is supplied to the accounting theorem. -/
structure ReceiverFiber {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
    (v : C→ℝ) (w : C→I→ℝ) where
  weights : J→ℝ
  cell : J→(C×I)→(C×I)→ℝ
  weight_nonneg : ∀ j,0≤weights j
  cell_nonneg : ∀ j p q,0≤cell j p q
  cell_normalized : ∀ j,∑ q,∑ p,cell j p q=1
  product_marginal : ∀ p q,∑ j,weights j*cell j p q=flatMass v w p*flatMass v w q

section History
variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]
variable {v : C→ℝ} {w : C→I→ℝ}

noncomputable def oneMean (w z : C→I→ℝ) (j : C) := ∑ i,w j i*z j i

noncomputable def historyE (v : C→ℝ) (w z : C→I→ℝ) :=
  ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))

noncomputable def historyU (v : C→ℝ) (w z : C→I→ℝ) :=
  ∑ j,v j*(∑ l,v l*(∑ i,w j i*(∑ a,w l a*bitEntropy (z j i*z l a))))

noncomputable def historyCommonU (v : C→ℝ) (w z : C→I→ℝ) :=
  ∑ j,v j*(∑ l,w j l*(∑ i,w j i*bitEntropy (z j i*z j l)))

noncomputable def historyVar (v : C→ℝ) (w z : C→I→ℝ) (m : ℝ) :=
  (∑ j,v j*(oneMean w z j)^2)-m^2

noncomputable def historyHinge (v : C→ℝ) (w z : C→I→ℝ) :=
  ∑ j,v j*max 0 (0.09-oneMean w z j)

noncomputable def pairOm (z : C→I→ℝ) (p q : C×I) : ℝ := flatRate z p*flatRate z q
noncomputable def recOm (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (j : J) :=
  ∑ q,∑ p,R.cell j p q*pairOm z p q
noncomputable def recZero (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (j : J) :=
  ∑ q,∑ p,R.cell j p q*((1-flatRate z p)*(1-flatRate z q))
noncomputable def histAlpha (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (m : ℝ) :=
  ∑ j,R.weights j*((1-recOm R z j)*KL (recZero R z j/(1-recOm R z j)) (sourceρ m))
noncomputable def histGK (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) :=
  ∑ j,R.weights j*(∑ q,∑ p,R.cell j p q*KL (pairOm z p q) (recOm R z j))

noncomputable def poolCrossEntropy (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (a m : ℝ) :=
  ∑ j,R.weights j*KL
    (1-(∑ q,∑ p,R.cell j p q*kernel a (flatRate z p) (flatRate z q)))
    (FranklV22YZLateBinomialEndpoints.w a m)

noncomputable def originalD (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (m : ℝ) :=
  0.03*poolCrossEntropy R z (1/4) m+0.97*poolCrossEntropy R z (1/8) m

/-- Actual pre-averaging raw outer local score, before adding the
nonnegative rank/receiving reserves. All three information terms come
from the same conditional two-arm receipt. -/
noncomputable def rawLabelledCore (allowance : ℝ) (R : ReceiverFiber (J:=J) v w)
    (z : C→I→ℝ) (m : ℝ) :=
  core allowance m (historyE v w z) (historyU v w z) (historyCommonU v w z)
    (historyVar v w z m) (historyHinge v w z) (histAlpha R z m) (histGK R z) (originalD R z m)

theorem productU_is_labelledU (v : C→ℝ) (w z : C→I→ℝ) :
    (∑ q,flatMass v w q*(∑ p,flatMass v w p*bitEntropy (pairOm z p q)))=historyU v w z := by
  unfold historyU
  simp only [Fintype.sum_prod_type,flatMass,flatRate,pairOm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (z l a) (z j i)]
  ring

theorem actual_receiver_mixed_loss (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (m : ℝ)
    (M : 0.6112≤m) (MU : m<1) (hv : ∑ j,v j=1)
    (hw : ∀ j,∑ i,w j i=1) (hz : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m) :
    0≤histAlpha R z m ∧ 0≤histGK R z ∧
      originalD R z m≤xiMixed m*(bitEntropy (m*m)-historyU v w z-histGK R z)+0.12875*histAlpha R z m := by
  have X : ∀ p : C×I, flatRate z p∈Set.Icc (0:ℝ) 1 := fun p=>hz p.1 p.2
  have P : ∑ p,flatMass v w p=1 := by
    simp_rw [Fintype.sum_prod_type,flatMass,←Finset.mul_sum,hw,mul_one]
    exact hv
  have Me : ∑ p,flatMass v w p*flatRate z p=m := by
    simp_rw [Fintype.sum_prod_type,flatMass,flatRate,mul_assoc,←Finset.mul_sum]
    exact hm
  have Info := actual_cell_information_nonnegative (flatRate z) R.weights R.cell m
    ⟨by linarith only [M],MU⟩ X R.weight_nonneg R.cell_nonneg R.cell_normalized
  have Loss := original_S28_mixed_actual_receiver_loss m (flatMass v w) (flatRate z)
    R.weights R.cell (by linarith only [M]) MU X P Me R.weight_nonneg R.cell_nonneg
    R.cell_normalized R.product_marginal
  have U := productU_is_labelledU v w z
  dsimp only at Loss Info
  change 0≤histAlpha R z m ∧ 0≤histGK R z at Info
  refine ⟨Info.1,Info.2,?_⟩
  change originalD R z m≤xiMixed m*(bitEntropy (m*m)-
    (∑ q,flatMass v w q*(∑ p,flatMass v w p*bitEntropy (pairOm z p q)))-
    histGK R z)+0.12875*histAlpha R z m at Loss
  rwa [U] at Loss

/-- Discharges the previous abstract account input with actual receipt
and common-fibre entropy, without a numerical certificate or assumed
scalar score relation. -/
theorem original_labelledLower_le_raw_core (r : Row)
    (R : ReceiverFiber (J:=J) v w) (z : C→I→ℝ) (m : ℝ)
    (M : 0.6112≤m) (MU : m<1) (hv : ∑ j,v j=1)
    (hw : ∀ j,∑ i,w j i=1) (hz : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m) :
    labelledLower r v w z m≤rawLabelledCore (r.allowance:ℝ) R z m/sourceT := by
  obtain ⟨A,G,D⟩ := actual_receiver_mixed_loss R z m M MU hv hw hz hm
  exact raw_account_lower M MU A G D

end History
end FranklV22YZLateS30RawAccount
#print axioms FranklV22YZLateS30RawAccount.original_labelledLower_le_raw_core
