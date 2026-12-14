import Suite.FranklV22YZExteriorS4
import Suite.FranklV22YZExteriorLiteralConditionalCategory

namespace FranklV22YZExteriorS4
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZEndpointGibbs (E)
open FranklV22YZEndpointSharpActual (AB rawPsi rawR)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
variable {Ω C G : Type*} [Fintype Ω] [Fintype C] [Fintype G]

/-- The two forecasts are genuinely nested finite return laws: coarse
retains own predecessor, fine adds the actual supplied common receipt.
This applies the exact original S4 identity at every positive fine cell. -/
theorem actual_s4_nested_return_endpoint (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (R : ∀ z,coarse z=down (fine z))
    (d : Ω) (B : Ω→AB) (g : G) (g0 : 0<commonMass p fine g) :
    let P := categoryLaw p fine d B g
    let Q := categoryLaw p coarse d B (down g)
    (∀ a b,entropyChoice P a b+rawR P Q=E P (s4LogChoice Q a b)+s4Remainder P Q a b) ∧
    (∀ a b,0≤s4Remainder P Q a b) ∧
    ∃ a b,E P (s4LogChoice Q a b)≤rawPsi P+rawR P Q := by
  dsimp only
  let P := categoryLaw p fine d B g
  let Q := categoryLaw p coarse d B (down g)
  have P0 (b : AB) : 0≤P b := event_nonneg _ ((common_law_exact_factor p fine d p0 p1).2.2.1 g) _
  have Q0 (b : AB) : 0≤Q b :=
    event_nonneg _ ((common_law_exact_factor p coarse d p0 p1).2.2.1 (down g)) _
  have S (b : AB) (b0 : 0<P b) : 0<Q b := by
    obtain ⟨z,J,W⟩ := (categoryLaw_positive_iff p p0 p1 fine d B g b).mp b0
    obtain ⟨D,U⟩ := (positive_common_support p p0 p1 fine d g0 z).mp W
    have H : coarse z=down g := by rw [R,D]
    have C0 : 0<commonMass p coarse (down g) := H ▸ common_receipt_mass_positive_of_witness p p0 coarse z U
    have V := (positive_common_support p p0 p1 coarse d C0 z).mpr ⟨H,U⟩
    exact (categoryLaw_positive_iff p p0 p1 coarse d B (down g) b).mpr ⟨z,J,V⟩
  exact ⟨actual_s4_endpoint_identity P Q P0 Q0 S,actual_s4_remainder_nonnegative P Q P0 Q0 S,
    actual_s4_old_share_choice P Q P0 Q0 S⟩

end FranklV22YZExteriorS4
#print axioms FranklV22YZExteriorS4.actual_s4_nested_return_endpoint
