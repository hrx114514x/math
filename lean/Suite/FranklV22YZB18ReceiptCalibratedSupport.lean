import Suite.FranklV22YZB18CountSupport
import Suite.FranklV22YZB18PhysicalCountSpend
import Suite.FranklV22YZB18EntropyTowers
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FranklV22YZB18PhysicalCountSpend
open Real Set Filter
open FranklV22YZB18LiteralIdentity (W)
open FranklV22YZB18SlopePrice (Da)
open FranklV22YZB18SharpDisplacement (coeff)
open FranklV22YZLateB18CountInterface (avg edge)
open FranklV22YZB18CountConvexity (W_first original_W_quadratic_support)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateS30LiteralPrefix (commonLaw)

theorem minimizer_mode {b ell τ : ℝ} (B : b∈Ioo (0:ℝ) 1)
    (U : τ∈Ioo (0:ℝ) (1-b)) (F : edge b ≤ τ)
    (Min : ∀ s∈Icc (edge b) (1-b), W ell b τ≤W ell b s) :
    deriv (W ell b) τ=0 ∨ (τ=edge b ∧ 0≤deriv (W ell b) τ) := by
  have D := W_first (ell:=ell) (show b∈Ico (0:ℝ) 1 from ⟨B.1.le,B.2⟩) U
  rcases F.eq_or_lt with H|H
  · right
    have Q : 1∈posTangentConeAt (Icc (edge b) (1-b)) τ := by
      apply one_mem_posTangentConeAt_iff_frequently.mpr
      apply Filter.Eventually.frequently
      have E1 : ∀ᶠ s : ℝ in nhdsWithin τ (Ioi τ), τ<s := self_mem_nhdsWithin
      have E2n : ∀ᶠ s : ℝ in nhds τ, s<1-b := Iio_mem_nhds U.2
      have E2 : ∀ᶠ s : ℝ in nhdsWithin τ (Ioi τ), s<1-b :=
        E2n.filter_mono nhdsWithin_le_nhds
      filter_upwards [E1,E2] with s S1 S2
      exact ⟨F.trans S1.le,S2.le⟩
    have M : IsLocalMinOn (W ell b) (Icc (edge b) (1-b)) τ := by
      exact (show IsMinOn (W ell b) (Icc (edge b) (1-b)) τ from Min).localize
    have Z := M.hasFDerivWithinAt_nonneg (hasDerivAt_iff_hasFDerivAt.mp D).hasFDerivWithinAt Q
    rw [D.deriv]
    exact ⟨H.symm,by simpa using Z⟩
  · left
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [Ioo_mem_nhds H U.2] with s S
    exact Min s ⟨S.1.le,S.2.le⟩

/-- For a genuine normalized count receipt, literal W already pays the physical
quadratic reserve once its constrained minimizer is known to be strictly inside
the larger count interval. No support inequality or sign of a slope is assumed. -/
theorem actual_receipt_calibrated_support {I J : Type*} [Fintype I] [Fintype J]
    (law : I→ℝ) (receipt : I→J) (defaultPair : I) (j : J)
    (x y : I→ℝ) (A : ∀ i,0≤law i) (N : ∑ i,law i=1)
    (X : ∀ i,x i∈Icc (0:ℝ) 1) (Y : ∀ i,y i∈Icc (0:ℝ) 1)
    (ell τ : ℝ) (L : (0.58:ℝ)≤ell) :
    let a := commonLaw law receipt defaultPair j
    let p := fun i=>x i*y i
    let b := avg a p
    let t := avg a (fun i=>x i+y i-2*p i)
    let G := avg a (fun i=>KL (p i) b)
    b∈Ioo (0:ℝ) 1 → τ∈Ioo (0:ℝ) (1-b) → edge b≤τ →
    (∀ s∈Icc (edge b) (1-b), W ell b τ ≤ W ell b s) →
    -(0.565:ℝ)*G+2*Da*((t-τ)^2/(1-b)) ≤ W ell b t-W ell b τ := by
  dsimp only
  intro B U F Min
  let a := commonLaw law receipt defaultPair j
  let p := fun i=>x i*y i
  let b := avg a p
  let t := avg a (fun i=>x i+y i-2*p i)
  let G := avg a (fun i=>KL (p i) b)
  obtain ⟨_,_,H0,H1,_,_⟩ := FranklV22YZLateS30LiteralPrefix.common_law_exact_factor law receipt defaultPair A N
  have N1 : ∑ i,a i=1 := H1 j
  have T : t∈Icc (0:ℝ) (1-b) := by
    have E (i : I) := FranklV22YZLateB18CountInterface.actual_fine_count_interval (X i) (Y i)
    have T0 (i : I) : 0≤x i+y i-2*p i := by
      have F1 := mul_nonneg (X i).1 (sub_nonneg.mpr (Y i).2)
      have F2 := mul_nonneg (Y i).1 (sub_nonneg.mpr (X i).2)
      unfold p
      nlinarith only [F1,F2]
    refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (H0 j i) (T0 i)),?_⟩
    have V : t≤avg a (fun i=>1-p i) :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (E i).2 (H0 j i))
    rwa [FranklV22YZLateB18CountInterface.avg_sub,FranklV22YZB18EntropyTowers.avg_const,N1,one_mul] at V
  have VG : 0≤G := by
    apply Finset.sum_nonneg
    intro i _
    have P : p i∈Icc (0:ℝ) 1 := ⟨mul_nonneg (X i).1 (Y i).1,
      (mul_le_mul_of_nonneg_left (Y i).2 (X i).1).trans (by simpa using (X i).2)⟩
    exact mul_nonneg (H0 j i) (FranklV22YZEarlyOrientationVariational.KL_nonneg_exact B P)
  have D := FranklV22YZB18PhysicalDisplacement.actual_count_receipt_displacement law receipt defaultPair j x y A N X Y
  exact actual_one_receipt_W_support_spend B L VG D.2
    (original_W_quadratic_support ⟨B.1.le,B.2⟩ U T) (minimizer_mode B U F Min)

end FranklV22YZB18PhysicalCountSpend
#print axioms FranklV22YZB18PhysicalCountSpend.actual_receipt_calibrated_support

