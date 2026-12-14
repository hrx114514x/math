import Suite.FranklV22YZExteriorS5OriginalRatePhysicalMixture

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {A C F K : Type*} [Fintype A] [Fintype C] [Fintype F] [Fintype K]

noncomputable def sourceRateFibreSum (down : F→C) (c : C) (v : F→ℝ) :=
  ∑ f,if down f=c then v f else 0

/-- Put the exact original per-coarse-cell score back on the unchanged
fine-receipt weights. Applies both to the Gram term and to the same
categorical relative entropy charged by the physical ledger. -/
theorem physical_rate_score_recover_fine_weights
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (fine : A→F) (coarse : A→C) (down : F→C)
    (d : A) (cat : A→K) (c : C)
    (C0 : 0<commonMass p coarse c) (score : (K→ℝ)→ℝ) :
    let M := commonMass p coarse c
    let μ := sourceRateMixtureWeight p fine coarse down c
    let U := sourceRateMixtureLaw p fine coarse down d cat c
    M*(∑ f,μ f*score (U f)) =
      sourceRateFibreSum down c (fun f=>commonMass p fine f*score (categoryLaw p fine d cat f)) := by
  classical
  dsimp only [sourceRateFibreSum]
  let M := commonMass p coarse c
  let m := commonMass p fine
  let μ := sourceRateMixtureWeight p fine coarse down c
  let U := sourceRateMixtureLaw p fine coarse down d cat c
  have Q := common_law_exact_factor p fine d p0 p1
  change M*(∑ f,μ f*score (U f)) = ∑ f,if down f=c then m f*score (categoryLaw p fine d cat f) else 0
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  by_cases Eq : down f=c
  · rw [if_pos Eq]
    have E : μ f=m f/M := by simp [μ,sourceRateMixtureWeight,Eq,M,m]
    rcases eq_or_lt_of_le (Q.1 f) with Z | Z
    · have Z0 : m f=0 := Z.symm
      simp [E,Z0]
    · have E0 : 0<μ f := E.symm ▸ div_pos Z C0
      have U0 : U f=categoryLaw p fine d cat f := if_pos E0
      have S : M*(m f/M)=m f := by
        rw [mul_comm,div_mul_cancel₀ _ C0.ne']
      rw [U0,E,←mul_assoc,S]
  · rw [if_neg Eq]
    have Z : μ f=0 := by simp [μ,sourceRateMixtureWeight,Eq]
    simp [Z]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.physical_rate_score_recover_fine_weights
