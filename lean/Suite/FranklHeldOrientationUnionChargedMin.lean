import Suite.FranklHeldOrientationUnionGlobal
import Suite.FranklHeldOrientationEtaThinningCap
import Suite.FranklHeldOrientationHistoricalCountTCCharge
import Suite.FranklHeldOrientationHistoricalCountTCChargeTwo

namespace FranklHeldOrientationUnionGlobal
open Real Set Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorHeldReference
open FranklHeldOrientationEtaThinning FranklHeldOrientationUnionPrefix
open FranklHeldOrientationJointResidue FranklHeldOrientationHistoricalCountReference
open FranklHeldOrientationChronologicalTC FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory
open Classical
noncomputable section
set_option maxHeartbeats 3500000

def sourceEtaMaximum {M : ℕ} (Mpos : 0<M) (j : ℕ) (r : Fin M→ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,Mpos⟩,mem_univ _⟩ (fun i=>eta (sourceThinning j) (positiveCountOne (r i)))

theorem local_eta_le_source_maximum {M : ℕ} (Mpos : 0<M) (j : ℕ) (r : Fin M→ℝ) (i : Fin M) :
    eta (sourceThinning j) (positiveCountOne (r i))≤sourceEtaMaximum Mpos j r :=
  Finset.le_sup' (fun i=>eta (sourceThinning j) (positiveCountOne (r i))) (mem_univ i)

theorem actual_source_eta_maximum_bound {M : ℕ} (Mpos : 0<M) (j : ℕ) (J : j≠0)
    (r : Fin M→ℝ) (P : ∀ i,r i∈Ioo (0:ℝ) 1) (B : ∀ i,r i≤2/5) :
    sourceEtaMaximum Mpos j r≤eta (sourceThinning j) (3/4) := by
  apply Finset.sup'_le
  intro i _
  have A : sourceThinning j∈Ioo (0:ℝ) 1 :=
    ⟨pow_pos (by norm_num) _,pow_lt_one₀ (by norm_num) (by norm_num) J⟩
  apply eta_antitone_in_reference A (by norm_num) (positive_count_one_inside (P i))
  rw [positive_count_one_closed_form (P i)]
  apply (le_div_iff₀ (show 0<2-r i by linarith [(P i).2])).2
  linarith only [B i]

/-- The uncharged second branch of bd10 (1), with its literal posterior deficit
against the conditional of the product of actual bivariate singleton laws. -/
theorem actual_tilted_union_with_original_max {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0) (Mpos : 0<M)
    (df : (A×A)×(Fin j→A×A)) (R : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    let G := sourceHighUnion H ∘ Prod.fst
    let K := actualSourceHighCount H ∘ Prod.fst
    let J₀ := ∑ u,commonMass w U u*KL (categoryLaw w U df G u)
      (fun g=>commonLaw (productJoint w G U) Prod.snd (G df,U df) u (g,u))
    TC w U ≤ TC w G + sourceEtaMaximum Mpos j (originalHighSitePresence p H)*(TC w K-TC w G)
      -J₀+conditionalTC w U K := by
  have S := actual_tilted_union_branch_with_site_cap p p0 p1 d H X J df R
    (sourceEtaMaximum Mpos j (originalHighSitePresence p H))
    (local_eta_le_source_maximum Mpos j (originalHighSitePresence p H))
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  dsimp only at S ⊢
  let G := sourceHighUnion H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  rw [joint_residue_uses_true_joint_product_reference _ W.1 W.2 df G U (G df,U df)] at S
  linarith only [S]

/-- bd10(1) for the two original charged return counts currently certified.
The second limb itself is checked above for every positive j. -/
theorem actual_bd10_two_or_three_returns_TC_min {A : Type*} [Fintype A] {M N j : ℕ}
    (jj : j=2∨j=3) (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (Mpos : 0<M)
    (df : (A×A)×(Fin j→A×A)) (P : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit (j:=j) H i z
    let G := sourceHighUnion H ∘ Prod.fst
    let K := actualSourceHighCount H ∘ Prod.fst
    let h := push H p
    let k := push pairCountWord (originalHighPairLaw p H)
    let C := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let dK := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    let dG := TC w G
    let J₀ := ∑ u,commonMass w U u*KL (categoryLaw w U df G u)
      (fun g=>commonLaw (productJoint w G U) Prod.snd (G df,U df) u (g,u))
    let e := sourceEtaMaximum Mpos j (originalHighSitePresence p H)
    TC w U ≤ min ((1-sourceThinning j)*dK) (dG+e*(dK-dG)-J₀) +
      (heldOrientationExponent (2^j)/(2^j:ℝ))*
        ((j:ℝ)*(2*C-dK)+conditionalTC w (actualHighPairs H) K) := by
  let w := retainedSourceAndReturns p d H X j
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  let G := sourceHighUnion H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let K := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let h := push H p
  let k := push pairCountWord (originalHighPairLaw p H)
  let C := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
  let dK := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
  let dG := TC w G
  let J₀ := ∑ u,commonMass w U u*KL (categoryLaw w U df G u)
      (fun g=>commonLaw (productJoint w G U) Prod.snd (G df,U df) u (g,u))
  let e := sourceEtaMaximum Mpos j (originalHighSitePresence p H)
  let cost := (heldOrientationExponent (2^j)/(2^j:ℝ))*
        ((j:ℝ)*(2*C-dK)+conditionalTC w (actualHighPairs H) K)
  have j0 : j≠0 := by rcases jj with rfl|rfl <;> decide
  have powCase : 2^j=4∨2^j=8 := by rcases jj with rfl|rfl <;> decide
  have DK : TC w K=dK := actual_retained_count_TC_is_source_DK (j:=j) p p0 p1 d H X
  have B := actual_tilted_union_with_original_max p p0 p1 d H X j0 Mpos df P
  change TC w U≤dG+e*(TC w K-dG)-J₀+conditionalTC w U K at B
  rw [DK] at B
  have Hc := actual_held_weighted_TC_KL_budget powCase p p0 p1 d H X df
    (originalHighSitePresence p H) P (fun _=>(false,false))
  have Hprice := actual_held_fibre_input_price p p0 p1 d H X df P
  dsimp only at Hc Hprice
  rw [Hprice] at Hc
  have Hc' : conditionalTC w U K≤cost := by
    unfold cost
    rw [add_comm ((j:ℝ)*(2*C-dK))]
    exact Hc
  have B' := B.trans (add_le_add_left Hc' _)
  have A' : TC w U≤(1-sourceThinning j)*dK+cost := by
    rcases jj with hJ|hJ
    · subst j
      have N := FranklHeldOrientationHistoricalCountTCLedgerTwo.actual_two_returns_charged_TC_first_branch
        p p0 p1 d H X df P
      dsimp only at N
      unfold cost
      norm_num [sourceThinning]
      unfold TC
      linarith only [N]
    · subst j
      have N := FranklHeldOrientationHistoricalCountTCLedger.actual_three_returns_charged_TC_first_branch
        p p0 p1 d H X df P
      dsimp only at N
      unfold cost
      norm_num [sourceThinning]
      unfold TC
      linarith only [N]
  change TC w U≤min ((1-sourceThinning j)*dK) (dG+e*(dK-dG)-J₀)+cost
  by_cases S : (1-sourceThinning j)*dK≤dG+e*(dK-dG)-J₀
  · rw [min_eq_left S]
    exact A'
  · rw [min_eq_right (le_of_not_ge S)]
    exact B'

end
end FranklHeldOrientationUnionGlobal
#print axioms FranklHeldOrientationUnionGlobal.actual_tilted_union_with_original_max
#print axioms FranklHeldOrientationUnionGlobal.actual_bd10_two_or_three_returns_TC_min
