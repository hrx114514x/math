import Suite.FranklV22YZB18SameReceiptBridge
import Suite.FranklV22YZB20ActualCommon

namespace FranklV22YZB18LiteralB37
open Real Set Finset
open FranklV22YZLateS30RawAccount
open FranklV22YZB18SameReceiptBridge (pairLaw actual_same_raw_count_receipt_reserve)
open FranklV22YZB18ReceiverB47 (actual_fixed_cut_B47 sourceCountOne)
open FranklV22YZB18CalibratedCountEndpoints (ellAt)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (actualScalar commonSlack W M)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB20ActualCommon (tplus commonKernel original_B20_copied_common_slack_nonnegative)
open FranklV22YZLateB18CountInterface (avg edge)
open FranklV22YZLateRankMeanMonotone (normRank)
open FranklV22YZEarlyRawTransfer (sourceS sourceθ sourceT sourceΓ)
open FranklV22YZEarlyTangent (A0)

variable {C I J : Type*} [Fintype C] [Fintype I] [Fintype J]

theorem flatMass_normalized (v : C→ℝ) (w : C→I→ℝ)
    (V : ∑ c,v c=1) (W : ∀ c,∑ i,w c i=1) :
    ∑ p,flatMass v w p=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [flatMass,←Finset.mul_sum,W,mul_one]
  exact V

theorem flatRate_mean (v : C→ℝ) (w z : C→I→ℝ) :
    (∑ p,flatMass v w p*flatRate z p)=∑ c,v c*(∑ i,w c i*z c i) := by
  rw [Fintype.sum_prod_type]
  simp_rw [flatMass,flatRate,mul_assoc,←Finset.mul_sum]

/-- Exact original B.37 lower inequality for the actual supported copy law and
the same deterministic count history used by the physical raw score. The
strict positive numerical scalar bound (B.18(i)) is explicitly not assumed
for this lower inequality. -/
theorem actual_original_B37_lower
    (v : C→ℝ) (w z : C→I→ℝ) (countPrefix : (C×I)→(C×I)→J) (defaultWord : C×I)
    (m q ζ recv mask pooled early : ℝ)
    (V0 : ∀ c,0≤v c) (V1 : ∑ c,v c=1)
    (W0 : ∀ c i,0≤w c i) (W1 : ∀ c,∑ i,w c i=1) (Z : ∀ c i,z c i∈Icc (0:ℝ) 1)
    (HM : m∈Icc (0.6112:ℝ) 0.640) (HQ : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q)
    (Mean : ∑ c,v c*(∑ i,w c i*z c i)=m)
    (Fit : historyE v w z=m*A0 q) :
    let R := receiverOfReceipt v w countPrefix defaultWord V0 W0
    let eCommon := ∑ c,v c*(∑ i,w c i*commonKernel m q (z c i))
    let S := actualScalar (pairLaw v w) (fun s=>pairOm z s.1 s.2) (φ (ellAt m q))
      m (ellAt m q) (m*A0 q) (tplus m q) eCommon
    let CS := commonSlack m (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z)
      (tplus m q) eCommon
    let paired :=
      lateScore m ζ (delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
        (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m))
        (historyHinge v w z) recv mask pooled +0.00145+early/originalR
    0≤CS ∧
      ∃ τ : J→ℝ,
        (∀ j,τ j∈Icc (edge (recOm R z j)) (1-recOm R z j) ∧
          W (ellAt m q) (recOm R z j) (τ j)=φ (ellAt m q) (recOm R z j)) ∧
        S+CS+(originalB*recv+originalL*mask+pooled)+originalL*normRank sourceθ sourceS ζ m+
          8.14*histGK R z+2*Da*avg R.weights (fun j=>(sourceCountOne R z j-τ j)^2/(1-recOm R z j))+
          early/originalR ≤ paired := by
  classical
  dsimp only
  let R := receiverOfReceipt v w countPrefix defaultWord V0 W0
  let Ec := ∑ c,v c*(∑ i,w c i*commonKernel m q (z c i))
  have N := flatMass_normalized v w V1 W1
  have E := (flatRate_mean v w z).trans Mean
  have Zf : ∀ p,flatRate z p∈Icc (0:ℝ) 1 := fun p=>Z p.1 p.2
  have PM : m∈Ioo (0:ℝ) 1 := ⟨by linarith [HM.1],by linarith [HM.2]⟩
  have CB := original_B20_copied_common_slack_nonnegative v w z m q V0 V1 W0 W1 Z HM HQ MQ
  have I := actual_fixed_cut_B47 R z m (ellAt m q) q (tplus m q) Ec ζ recv mask pooled
    (φ (ellAt m q)) PM N E Zf Fit
  obtain ⟨τ,A,LB⟩ := actual_same_raw_count_receipt_reserve v w z countPrefix defaultWord V0 W0 N Zf m q HM HQ
  refine ⟨CB,τ,A,?_⟩
  dsimp only at I
  change lateScore m ζ (delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
        (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m))
      (historyHinge v w z) recv mask pooled+0.00145 =
    actualScalar (pairLaw v w) (fun s=>pairOm z s.1 s.2) (φ (ellAt m q))
      m (ellAt m q) (m*A0 q) (tplus m q) Ec+
    commonSlack m (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z) (tplus m q) Ec+
    (originalB*recv+originalL*mask+pooled)+originalL*normRank sourceθ sourceS ζ m+M*histGK R z+
    (avg R.weights (fun j=>W (ellAt m q) (recOm R z j) (sourceCountOne R z j))-
      avg (pairLaw v w) (fun s=>φ (ellAt m q) (pairOm z s.1 s.2))) at I
  change _ ≤ lateScore m ζ (delta m (historyE v w z) (historyU v w z) (historyCommonU v w z)
        (historyVar v w z m) (histAlpha R z m) (histGK R z) (originalD R z m))
      (historyHinge v w z) recv mask pooled+0.00145+early/originalR
  rw [I]
  have H := add_le_add_right (add_le_add_left LB
    (actualScalar (pairLaw v w) (fun s=>pairOm z s.1 s.2) (φ (ellAt m q))
      m (ellAt m q) (m*A0 q) (tplus m q) Ec+
    commonSlack m (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z) (tplus m q) Ec+
    (originalB*recv+originalL*mask+pooled)+originalL*normRank sourceθ sourceS ζ m)) (early/originalR)
  simpa only [add_assoc] using H

end FranklV22YZB18LiteralB37
#print axioms FranklV22YZB18LiteralB37.actual_original_B37_lower
