import Suite.FranklGapConcentration
import Suite.FranklGapTelescoping
import Suite.FranklScalarEndpoint

namespace FranklBinaryGapScalar
open Finset Real FranklPivotPrice

/-- The complete gap objective after the marked rows have been extracted in
the binary-coefficient case of Lemma 2. It permits every placement of the
gaps (even before the first marked row), not just a single-gap optimizer. -/
theorem binary_gap_objective (r : ℕ) (hr : 0 < r) (d : ℕ → ℝ)
    (hd : ∀ a < r, 0 ≤ d a) (hD : 0 < ∑ a ∈ range r, d a) :
    let D := ∑ a ∈ range r, d a
    let M := (r:ℝ)+D
    (∑ a ∈ range r, d a * (-log ((a:ℝ)+1)/M)) +
      ∑ k ∈ Ico 1 r, harmonic ((k:ℝ) + ∑ a ∈ range k, d a) ≤
      ((r:ℝ)/M)*log (r:ℝ) := by
  dsimp only
  let D := ∑ a ∈ range r, d a
  let M := (r:ℝ)+D
  have hD' : 0 < D := hD
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hM : 0 < M := by dsimp [M]; positivity
  change (∑ a ∈ range r, d a * (-log ((a:ℝ)+1)/M)) +
      ∑ k ∈ Ico 1 r, harmonic ((k:ℝ) + ∑ a ∈ range k, d a) ≤
      ((r:ℝ)/M)*log (r:ℝ)
  apply FranklGapConcentration.gap_endpoints_suffice (range r) (Ico 1 r)
    range (fun k : ℕ => (k:ℝ)) d (fun a : ℕ => -log ((a:ℝ)+1)/M)
    (((r:ℝ)/M)*log (r:ℝ))
  · intro k hk b hb
    exact mem_range.mpr ((mem_range.mp hb).trans (mem_Ico.mp hk).2)
  · intro k hk
    exact_mod_cast (show 0 < k from (mem_Ico.mp hk).1)
  · intro a ha
    exact hd a (mem_range.mp ha)
  · exact hD
  · intro a ha
    have ha' : a < r := mem_range.mp ha
    simp only [mem_range]
    change D * (-log ((a:ℝ)+1)/M) +
      ∑ k ∈ Ico 1 r, harmonic ((k:ℝ) + if a < k then D else 0) ≤
      ((r:ℝ)/M)*log (r:ℝ)
    rw [FranklGapTelescoping.harmonic_gap_vertex r a D ha' hD'.le]
    have hb : 0 < (a:ℝ)+1 := by positivity
    have hh := FranklScalarEndpoint.scalar_endpoint_binary
      (r := (r:ℝ)) (d := D) (b := (a:ℝ)+1) hr' hD'.le hb
    change ((r:ℝ)/M)*log (M/(r:ℝ)) + (D/M)*log (M/((a:ℝ)+1)) ≤ _ at hh
    rw [log_div hM.ne' hr'.ne', log_div hM.ne' hb.ne'] at hh
    have hw : (r:ℝ)/M + D/M = 1 := by dsimp [M]; field_simp
    have he := congrArg (fun t : ℝ => t*log M) hw
    have hE : D*(-log ((a:ℝ)+1)/M) = -(D/M)*log ((a:ℝ)+1) := by ring
    rw [hE]
    change _ + (log M - _) ≤ _
    linarith

end FranklBinaryGapScalar

#print axioms FranklBinaryGapScalar.binary_gap_objective
