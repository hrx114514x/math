import Suite.FranklV22YZLateS30LiteralPooledReceipt
import Suite.FranklV22YZFeatureTransfer

namespace FranklV22YZLateS30LiteralUnpaidDomain
open Real Set Finset
open scoped BigOperators
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZLateS30LiteralPrefix
  (forecast forecast_domain commonMass commonJoint commonLaw common_law_exact_factor
   common_fibre_expectation common_cell_mean_is_original_coarse_forecast)
open FranklV22YZFeatureTransfer (chi feature_entropy_coarsening)

section Feature
variable {Ω C P : Type*} [Fintype Ω] [Fintype C] [Fintype P]

theorem common_mass_expectation (law : Ω→ℝ) (co : Ω→C) (f : C→ℝ) :
    (∑ c,commonMass law co c*f c)=∑ x,law x*f (co x) := by
  classical
  simp_rw [commonMass,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have E (c : C) : commonJoint law co c x*f c =
      if co x=c then law x*f (co x) else 0 := by
    unfold commonJoint
    by_cases H : co x=c <;> simp [H]
  simp_rw [E]
  simp

noncomputable def prefixFeature (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) :=
  ∑ x,law x*chi (forecast law pre isOmitted (pre x))

noncomputable def prefixEntropy (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) :=
  ∑ x,law x*binEntropy (forecast law pre isOmitted (pre x))

/-- Earlier actual predecessor labels are the deterministic coarsening
of the original full-other labels. The exact nonlinear feature drops
and the binary entropy rises on that same law. -/
theorem actual_prefix_feature_entropy_coarsening (law : Ω→ℝ) (fine : Ω→P)
    (forget : P→C) (isOmitted : Ω→Bool) (defWord : Ω)
    (N0 : ∀ x,0≤law x) (N1 : ∑ x,law x=1) :
    prefixFeature law (forget ∘ fine) isOmitted≤prefixFeature law fine isOmitted ∧
      prefixEntropy law fine isOmitted≤prefixEntropy law (forget ∘ fine) isOmitted := by
  let co := forget ∘ fine
  let v := commonMass law co
  let w := commonLaw law co defWord
  let x (o : Ω) := forecast law fine isOmitted (fine o)
  let y (i : C) := ∑ o,w i o*x o
  obtain ⟨V0,_,W0,W1,_,_⟩ := common_law_exact_factor law co defWord N0 N1
  have J := feature_entropy_coarsening x w v y (fun o=>forecast_domain law fine isOmitted (fine o) N0)
    W0 V0 W1 (fun _=>rfl)
  have Eq (g : ℝ→ℝ) : (∑ i,v i*g (y i))=∑ o,law o*g (forecast law co isOmitted (co o)) := by
    calc
      _ = ∑ i,v i*g (forecast law co isOmitted i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases H : 0<v i
        · have F : y i=forecast law co isOmitted i :=
            common_cell_mean_is_original_coarse_forecast law fine isOmitted forget i defWord N0 H
          rw [F]
        · have Z : v i=0 := le_antisymm (le_of_not_gt H) (V0 i)
          rw [Z,zero_mul,zero_mul]
      _ = _ := common_mass_expectation law co (fun i=>g (forecast law co isOmitted i))
  obtain ⟨L,R⟩ := J
  rw [Eq chi,common_fibre_expectation law co defWord N0 N1 (fun o=>chi (x o))] at L
  rw [Eq binEntropy,common_fibre_expectation law co defWord N0 N1 (fun o=>binEntropy (x o))] at R
  exact ⟨L,R⟩

theorem actual_full_other_feature_stop_transfers (law : Ω→ℝ) (fine : Ω→P)
    (forget : P→C) (isOmitted : Ω→Bool) (defWord : Ω) (m : ℝ)
    (N0 : ∀ x,0≤law x) (N1 : ∑ x,law x=1) (M : 0<m)
    (Stop : 0.350<prefixEntropy law fine isOmitted ∨ prefixFeature law fine isOmitted/m≤0.158) :
    0.350<prefixEntropy law (forget ∘ fine) isOmitted ∨
      prefixFeature law (forget ∘ fine) isOmitted/m≤0.158 := by
  obtain ⟨F,E⟩ := actual_prefix_feature_entropy_coarsening law fine forget isOmitted defWord N0 N1
  rcases Stop with H|H
  · exact Or.inl (H.trans_le E)
  · exact Or.inr ((div_le_div_of_nonneg_right F M.le).trans H)


end Feature
end FranklV22YZLateS30LiteralUnpaidDomain
#print axioms FranklV22YZLateS30LiteralUnpaidDomain.actual_prefix_feature_entropy_coarsening

#print axioms FranklV22YZLateS30LiteralUnpaidDomain.actual_full_other_feature_stop_transfers
