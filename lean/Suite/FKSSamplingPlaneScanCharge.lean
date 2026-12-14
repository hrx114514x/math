import Suite.FKSSamplingPickNearPlane
import Suite.FKSSamplingOraclePriceGrid

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Phase ledger for the real anchored plane scan. Each anchor checks
at most all labels for its sparse candidate, sums at most those labels,
and performs bounded-degree rank/epsilon computation and comparisons.
The separate incidence tally covers line and point tests on finite rows. -/
def samplingPlaneScanRatCharge (ed : E→Finset V) (q : E→ℚ) : ℕ :=
  ∑ e : E,(Fintype.card E+(samplingPlaneAnchor ed q e).card+24)

def samplingPlaneScanIncidenceCharge (ed : E→Finset V) (q : E→ℚ) : ℕ :=
  ∑ e : E,
    let S := samplingPlaneAnchor ed q e
    let v := Fintype.card V
    Fintype.card E+2*S.card*v+S.card^2*v^2+v*v*S.card+S.card+v+4

theorem sampling_plane_scan_charged_budget (ed : E→Finset V) (q : E→ℚ) :
    let m := Fintype.card E
    let v := Fintype.card V
    samplingPlaneScanRatCharge ed q≤m*(2*m+24) ∧
    samplingPlaneScanIncidenceCharge ed q≤m*(m+2*m*v+m^2*v^2+v*v*m+m+v+4) := by
  intro m v
  constructor
  · unfold samplingPlaneScanRatCharge
    calc
      _ ≤ ∑ _e : E,(2*m+24) := by
        apply Finset.sum_le_sum
        intro e _
        have H : (samplingPlaneAnchor ed q e).card≤m := Finset.card_le_univ _
        omega
      _ = _ := by simp [m]
  · unfold samplingPlaneScanIncidenceCharge
    calc
      _ ≤ ∑ _e : E,(m+2*m*v+m^2*v^2+v*v*m+m+v+4) := by
        apply Finset.sum_le_sum
        intro e _
        have H : (samplingPlaneAnchor ed q e).card≤m := Finset.card_le_univ _
        dsimp only
        gcongr
      _ = _ := by simp [m]

/-- Exact rank arithmetic of a positive-rank eligible-plane test: the
deficit can add only the rank's denominator to the base grid. The
eligibility cutoff is on the fixed 1000*n^8 grid. -/
theorem sampling_plane_scan_scalar_grid (q : E→ℚ) (S : Finset E) (k n D : ℕ)
    (hk : 0<k) (hn : 0<n) (hq : ∀ e,denominatorGrid D (q e)) :
    denominatorGrid (D*k) (samplingRankFactorRat k-∑ e∈S,q e) ∧
      denominatorGrid (1000*n^8) (31*(k:ℚ)^3*samplingPlaneEpsRat n) := by
  have hk' : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  have hRank : denominatorGrid k (samplingRankFactorRat k) := by
    refine ⟨(k:ℤ)*((k:ℤ)-1)+1,?_⟩
    unfold samplingRankFactorRat
    push_cast
    field_simp [hk'] <;> ring
  have hSum : denominatorGrid D (∑ e∈S,q e) := by
    induction S using Finset.induction_on with
    | empty => simpa using denominatorGrid_zero D
    | @insert e S he ih =>
      rw [Finset.sum_insert he]
      exact denominatorGrid_add (hq e) ih
  refine ⟨denominatorGrid_sub (denominatorGrid_multiple (Nat.dvd_mul_left _ _) hRank)
    (denominatorGrid_multiple (Nat.dvd_mul_right _ _) hSum),?_⟩
  refine ⟨31*(k:ℤ)^3,?_⟩
  unfold samplingPlaneEpsRat
  push_cast
  field_simp [hn']

#print axioms sampling_plane_scan_charged_budget
#print axioms sampling_plane_scan_scalar_grid
end FKS
