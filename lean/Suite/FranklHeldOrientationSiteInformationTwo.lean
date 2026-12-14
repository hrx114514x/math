import Suite.FranklHeldOrientationBinomialTiltFourKL
import Suite.FranklHeldOrientationPhysicalCountChannel
import Suite.FranklHeldOrientationPhysicalCountMarginal
import Suite.FranklV22YZExteriorS4ConditionalInfo

namespace FranklHeldOrientationSiteInformationTwo
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHeldReference FranklV22YZExteriorReturnedPoolProjection
open FranklHeldOrientationBinomialTiltEight FranklHeldOrientationPhysicalCountChannel
open FranklHeldOrientationPhysicalCountMarginal FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZReceiptFuture
open FranklV22YZLateS30RawPayments (countReceiptInfo finiteKL)
open Classical
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond
local notation "Kb" => FranklV22YZEarlyCountCurvature.KL

theorem entropy_conditioned_on_unit {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1) (g : Ω→K) :
    hc w g (fun _=>())=hObs w g := by
  have h0 : hObs w (fun _ : Ω=>())=0 := by
    unfold hObs FranklV22YZEndpointGibbs.H FranklV22YZEndpointGibbs.E push
    simp [w1]
  unfold FranklV22YZReceiptFuture.cond
  rw [h0,sub_zero]
  exact det_relabel_equal w w0 _ _ ⟨Prod.snd,rfl⟩ ⟨fun k=>((),k),rfl⟩

theorem normalized_bool_finiteKL (P Q : Bool→ℝ) (P1 : ∑ b,P b=1) (Q1 : ∑ b,Q b=1) :
    finiteKL P Q=Kb (P true) (Q true) := by
  rw [Fintype.sum_bool] at P1 Q1
  unfold finiteKL FranklV22YZEarlyCountCurvature.KL
  rw [Fintype.sum_bool,show P false=1-P true by linarith,show Q false=1-Q true by linarith]

theorem actual_two_return_site_information {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    {M N : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M)
    (obs : A×A→R) (df : (A×A)×(Fin 2→A×A))
    (rP : originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X 2
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=2) H i
    hObs w u-hc w u o ≤ (3/4:ℝ)*(hObs w c-hc w c o) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X 2
  let o := obs ∘ (Prod.fst : (A×A)×(Fin 2→A×A)→A×A)
  let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘
      (Prod.fst : (A×A)×(Fin 2→A×A)→A×A)
  let u := retainedHighPoolBit (j:=2) H i
  let r := originalHighSitePresence p H i
  let o0 : (A×A)×(Fin 2→A×A)→Unit := fun _=>()
  have W := retained_original_and_returns_normalized p p0 p1 d H X 2
  have C (k) : categoryLaw w o0 df c () k=seedQ r k :=
    actual_retained_site_count_binomial p p0 p1 d H X i df k
  have m0 : commonMass w o0 ()=1 := by simpa [commonMass,commonJoint,o0] using W.2
  have U0 : categoryLaw w o0 df u () true=FranklHeldOrientationBinomialTiltFour.outRate r := by
    have F := actual_posterior_count_drives_pool p p0 p1 d H X i 2 (by decide)
      (fun _=>()) df () (show 0<commonMass w o0 () by rw [m0]; norm_num)
    change categoryLaw w o0 df u () true =
      ∑ k,categoryLaw w o0 df c () k*sourceSeedPresence 2 k at F
    rw [F]
    simp only [C]
    rw [Fin.sum_univ_three]
    norm_num [sourceSeedPresence,FranklHeldOrientationBinomialTiltFour.outRate,
      seedQ,FranklHeldOrientationBinomialTiltFour.seedQ,Fin.ext_iff] <;> ring
  have S (b : R) (B : 0<commonMass w o b) :
      finiteKL (categoryLaw w o df u b) (categoryLaw w o0 df u ()) ≤
        (3/4:ℝ)*finiteKL (categoryLaw w o df c b) (categoryLaw w o0 df c ()) := by
    let P := categoryLaw w o df c b
    have P0 (k) : 0≤P k := by
      unfold P categoryLaw oneReturnEvent
      apply sum_nonneg
      intro z _
      split
      · exact (common_law_exact_factor w o df W.1 W.2).2.2.1 b z
      · exact le_rfl
    have P1 := categoryLaw_normalized w W.1 W.2 o df c b
    have F := actual_posterior_count_drives_pool p p0 p1 d H X i 2 (by decide) obs df b B
    change categoryLaw w o df u b true = ∑ k,P k*sourceSeedPresence 2 k at F
    rw [normalized_bool_finiteKL _ _ (categoryLaw_normalized w W.1 W.2 o df u b)
      (categoryLaw_normalized w W.1 W.2 o0 df u ()), F,U0]
    have D : (∑ k,P k*sourceSeedPresence 2 k)=(3/4:ℝ)*P 1+P 2 := by
      rw [Fin.sum_univ_three]
      norm_num [sourceSeedPresence,Fin.ext_iff]
      <;> ring
    rw [D,show categoryLaw w o0 df c ()=seedQ r by funext k; exact C k]
    exact FranklHeldOrientationBinomialTiltFour.actual_binomial_KL_four r rP P P0 P1
  have Sum : countReceiptInfo (commonMass w o) (categoryLaw w o df u)
      (fun _=>categoryLaw w o0 df u ()) ≤
        (3/4:ℝ)*countReceiptInfo (commonMass w o) (categoryLaw w o df c)
          (fun _=>categoryLaw w o0 df c ()) := by
    unfold countReceiptInfo
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    have m := (common_law_exact_factor w o df W.1 W.2).1 b
    rcases eq_or_lt_of_le m with Z|Z
    · simp [←Z]
    · rw [mul_left_comm (3/4:ℝ)]
      exact mul_le_mul_of_nonneg_left (S b Z) m
  have A1 := actual_nested_conditional_KL_entropy_gap w W.1 W.2 o0 o
    (fun _=>()) (fun _=>rfl) df u
  have A2 := actual_nested_conditional_KL_entropy_gap w W.1 W.2 o0 o
    (fun _=>()) (fun _=>rfl) df c
  rw [A1,A2,entropy_conditioned_on_unit w W.1 W.2 u,
    entropy_conditioned_on_unit w W.1 W.2 c] at Sum
  exact Sum

end
end FranklHeldOrientationSiteInformationTwo
#print axioms FranklHeldOrientationSiteInformationTwo.actual_two_return_site_information

