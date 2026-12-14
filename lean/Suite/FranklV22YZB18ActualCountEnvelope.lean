import Suite.FranklV22YZB18CountMinimizer
import Suite.FranklV22YZB18ReceiptCalibratedSupport

namespace FranklV22YZB18ActualCountEnvelope
open Real Set
open FranklV22YZLateB18CountInterface (avg edge)
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZLateS30LiteralPrefix (commonLaw)
open FranklV22YZEarlyCountCurvature (KL)

noncomputable def φ (ell b : ℝ) : ℝ :=
  sInf ((W ell b) '' Icc (edge b) (1-b))

theorem actual_count_envelope_attained {b ell : ℝ} (B : b∈Ioo (0:ℝ) 1) :
    ∃ τ∈Ioo (0:ℝ) (1-b), edge b≤τ ∧ W ell b τ=φ ell b ∧
      ∀ s∈Icc (edge b) (1-b), W ell b τ≤W ell b s := by
  obtain ⟨τ,U,F,M⟩ := FranklV22YZB18CountMinimizer.actual_count_minimizer_in_open_coarse (ell:=ell) B
  have H : IsLeast ((W ell b) '' Icc (edge b) (1-b)) (W ell b τ) := by
    refine ⟨⟨τ,⟨F,U.2.le⟩,rfl⟩,?_⟩
    rintro v ⟨s,S,rfl⟩
    exact M s S
  exact ⟨τ,U,F,H.csInf_eq.symm,M⟩

/-- For an actual nondegenerate coarse count receipt, the literal constrained
minimum has its original B.10 .565 displacement price. The true count
envelope is an attained infimum, not an arbitrary support function. -/
theorem actual_B10_nondegenerate_count_receipt {I J : Type*} [Fintype I] [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I) (j : J)
    (x y : I→ℝ) (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1)
    (ell : ℝ) (L : (0.58:ℝ)≤ell) :
    let a := commonLaw law receipt defaultPair j
    let p := fun i=>x i*y i
    let b := avg a p
    let t := avg a (fun i=>x i+y i-2*p i)
    let G := avg a (fun i=>KL (p i) b)
    b∈Ioo (0:ℝ) 1 →
    ∃ τ∈Icc (edge b) (1-b), W ell b τ=φ ell b ∧
      -(0.565:ℝ)*G+2*Da*((t-τ)^2/(1-b)) ≤ W ell b t-φ ell b := by
  dsimp only
  intro B
  obtain ⟨τ,U,E,PE,Min⟩ := actual_count_envelope_attained (ell:=ell) B
  have H := FranklV22YZB18PhysicalCountSpend.actual_receipt_calibrated_support
    law receipt defaultPair j x y A N X Y ell τ L B U E Min
  rw [PE] at H
  exact ⟨τ,⟨E,U.2.le⟩,PE,H⟩

end FranklV22YZB18ActualCountEnvelope
#print axioms FranklV22YZB18ActualCountEnvelope.actual_B10_nondegenerate_count_receipt

