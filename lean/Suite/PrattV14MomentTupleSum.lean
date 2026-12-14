import Suite.PrattV14SignedEndpointMajorization
import Suite.PrattV14PrimitiveAtomMass
import Suite.PrattV14MomentMainSum

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def actualSignedTupleMoment (r : ι→ℕ) (hr : ∀ i,Squarefree (r i))
    (S : Finset ℕ) (c : ℕ→ℂ) (sign : ι→Bool) (q N : ℕ) : ℂ := by
  classical
  letI (i : ι) : NeZero (r i) := ⟨(hr i).ne_zero⟩
  let D := actualCommonConductor r
  let hD := actualCommonConductor_squarefree r
  let hR (i : ι) := actualCommonConductor_covers r i (hr i)
  exact ∑ a : RawPrimitiveFrequency r,
    signedPrimitiveWeight r S (fun i=>c (r i)) sign a *
      ∑ j∈Finset.range N,signedActualPhase D hD r hR (fun i=> !(sign i)) a (q+j)

theorem actualSignedTupleMoment_le (r : ι→ℕ) (hr : ∀ i,Squarefree (r i))
    (S : Finset ℕ) (c : ℕ→ℂ) (sign : ι→Bool) (q N Z : ℕ) (hZ : ∀ i,r i≤Z)
    (C₀ : ℝ) (hC : 0≤C₀) (hc : ∀ i,‖c (r i)‖≤C₀/(r i:ℝ)) :
    ‖actualSignedTupleMoment r hr S c sign q N‖ ≤
      (N:ℝ)*actualPrimitiveMomentContribution r hr S c +
        (Z:ℝ)^(Fintype.card ι)*(C₀*(S.card:ℝ))^(Fintype.card ι) := by
  classical
  letI (i : ι) : NeZero (r i) := ⟨(hr i).ne_zero⟩
  let D := actualCommonConductor r
  let hD := actualCommonConductor_squarefree r
  let hR (i : ι) := actualCommonConductor_covers r i (hr i)
  letI : NeZero D := ⟨hD.ne_zero⟩
  letI : Fintype (RawPrimitiveFrequency r) := by unfold RawPrimitiveFrequency; infer_instance
  letI : Fintype (ActualSignedPrimitiveFrequency D r sign) := by unfold ActualSignedPrimitiveFrequency; infer_instance
  letI : Fintype (ActualFrequencySolution D r) := actualFrequencySolutionFintype D hD r hR
  letI : Fintype (ActualPrimitiveFrequencySolution D r) := by unfold ActualPrimitiveFrequencySolution; infer_instance
  have H := actual_signed_tuple_endpoint_bound D q N hD r hR (fun i=> !(sign i)) S (fun i=>c (r i))
    (signedPrimitiveWeight r S (fun i=>c (r i)) sign)
    (signedPrimitiveWeight_norm D hD r hR S (fun i=>c (r i)) sign)
  change ‖actualSignedTupleMoment r hr S c sign q N‖ ≤
    (N:ℝ)*actualPrimitiveMomentContribution r hr S c +
      (D:ℝ)*(∑ a : RawPrimitiveFrequency r,‖signedPrimitiveWeight r S (fun i=>c (r i)) sign a‖) at H
  refine H.trans (add_le_add_left ?_ _)
  apply mul_le_mul
  · exact_mod_cast actualCommonConductor_cutoff r hr Z hZ
  · exact signedPrimitiveWeight_abs_mass r S (fun i=>c (r i)) sign C₀ hC hc
  · exact Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  · positivity

#print axioms actualSignedTupleMoment_le
end
end Pratt
