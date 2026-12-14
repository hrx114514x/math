import Suite.FranklV22YZLateB18CountInterface

namespace FranklV22YZB18LiteralIdentity
open Real Finset
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateS30RawAccount
open FranklV22YZLateRankMeanMonotone (normRank)
open FranklV22YZLateB18CountInterface (avg avg_mul avg_sub)

noncomputable def M := originalB-sourceA
noncomputable def β := originalB+originalL-(2*sourceA-1)
noncomputable def dh := (sourceθ/originalR)*0.50/originalL
noncomputable def K0 (p t : ℝ) :=
  0.03*bitEntropy (p+(1/4)*t)+0.97*bitEntropy (p+(1/8)*t)-
    sourceA*((1-p)*bitEntropy (t/(1-p)))
noncomputable def W (ell p t : ℝ) := K0 p t-ell*t
noncomputable def C (ell m : ℝ) :=
  -(originalB+originalL)*referenceDiff+originalL*(rank m-rank sourceS)-originalF sourceS+
    0.00145+2*m*(1-m)*(ell-sourceA*log 2)
noncomputable def commonBaseline (m tplus envelopeMean : ℝ) :=
  originalK*m^2-tplus^2+envelopeMean

section Finite
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def actualScalar (a : I→ℝ) (p : I→ℝ)
    (phi : ℝ→ℝ) (m ell e tplus commonEnvelopeMean : ℝ) :=
  C ell m-β*e+avg a (fun i=>M*bitEntropy (p i)+phi (p i))+
    originalL*commonBaseline m tplus commonEnvelopeMean

noncomputable def commonSlack (m uc vC hinge tplus commonEnvelopeMean : ℝ) :=
  originalL*(uc-originalK*vC-dh*hinge-commonBaseline m tplus commonEnvelopeMean)

theorem avg_add_local {K : Type*} [Fintype K] (a f g : K→ℝ) :
    avg a (fun i=>f i+g i)=avg a f+avg a g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

/-- Literal (B.47): full algebra from the actual Appendix B.5 Delta, the
calibrated B.10 kernel, and the two elementary count/receiving entropy identities.
No identity between lateScore and an assumed scalar is a hypothesis. -/
theorem actual_B47_from_entropy_accounts
    (a : I→ℝ) (p : I→ℝ) (c pb tb : J→ℝ) (phi : ℝ→ℝ)
    (m ell e uc vC hinge α g Dpool tplus commonEnvelopeMean ζ recv mask pooled : ℝ)
    (countMean : avg c tb=2*m*(1-m))
    (countEntropy : α=2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m)-
      avg c (fun j=>(1-pb j)*bitEntropy (tb j/(1-pb j))))
    (receiveEntropy : originalF m-Dpool =
      0.03*avg c (fun j=>bitEntropy (pb j+(1/4)*tb j))+
      0.97*avg c (fun j=>bitEntropy (pb j+(1/8)*tb j))-bitEntropy m) :
    lateScore m ζ (delta m e (avg a (fun i=>bitEntropy (p i))) uc vC α g Dpool)
        hinge recv mask pooled + 0.00145 =
      actualScalar a p phi m ell e tplus commonEnvelopeMean+
      commonSlack m uc vC hinge tplus commonEnvelopeMean+
      (originalB*recv+originalL*mask+pooled)+originalL*normRank sourceθ sourceS ζ m +
      M*g+(avg c (fun j=>W ell (pb j) (tb j))-avg a (fun i=>phi (p i))) := by
  have LL : originalL ≠ 0 := by norm_num [originalL,sourceT,sourceΓ,sourceS]
  have H : originalL*dh=(sourceθ/originalR)*0.50 := by
    unfold dh
    have RR : originalR ≠ 0 := by norm_num [originalR,sourceθ,sourceS]
    field_simp [LL,RR] <;> ring
  have WK :
      avg c (fun j=>W ell (pb j) (tb j)) =
      (originalF m-Dpool+bitEntropy m)-
        sourceA*avg c (fun j=>(1-pb j)*bitEntropy (tb j/(1-pb j)))-ell*(2*m*(1-m)) := by
    unfold W K0
    rw [avg_sub,avg_sub,avg_add_local,avg_mul,avg_mul,avg_mul,avg_mul,countMean]
    linarith only [receiveEntropy]
  have EE : originalL*(dh*hinge)=(sourceθ/originalR)*0.50*hinge := by
    rw [←mul_assoc,H]
  simp only [actualScalar,commonSlack,avg_add_local,avg_mul,WK]
  unfold commonBaseline C β M lateScore delta baseB poolL
  rw [countEntropy]
  simp only [mul_sub,mul_add] at *
  rw [EE]
  unfold originalB originalL
  ring

end Finite
end FranklV22YZB18LiteralIdentity
#print axioms FranklV22YZB18LiteralIdentity.actual_B47_from_entropy_accounts
