import Suite.FranklV22YZExteriorS4S5SimultaneousPaid

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open FranklV22YZExteriorS4JPre FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open FranklV22YZEndpointSharpActual
open scoped BigOperators
open Classical

theorem supported_rawR_nonnegative (p q : AB→ℝ)
    (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (sup : ∀ z,0<p z→0<q z) :
    0≤rawR p q := by
  have L := push_kl J₁ p q p0 sup q0
  have R := push_kl J₂ p q p0 sup q0
  have A := KL_supported_nonneg (push F p) (push F q) (push_nonneg F p p0)
    ((push_total F p).trans p1) (push_nonneg F q q0) ((push_total F q).trans q1)
    (push_supported F p q p0 q0 sup)
  have B := KL_supported_nonneg (push S p) (push S q) (push_nonneg S p p0)
    ((push_total S p).trans p1) (push_nonneg S q q0) ((push_total S q).trans q1)
    (push_supported S p q p0 q0 sup)
  unfold rawR
  linarith only [L,R,A,B]

variable {Ω C G : Type*} [Fintype Ω] [Fintype C] [Fintype G]

theorem actual_nested_rawR_nonnegative (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z))
    (d : Ω) (b : Ω→AB) :
    0≤∑ g,commonMass p fine g*rawR (categoryLaw p fine d b g) (categoryLaw p coarse d b (down g)) := by
  apply sum_nonneg
  intro g _
  have FF := common_law_exact_factor p fine d p0 p1
  have CC := common_law_exact_factor p coarse d p0 p1
  rcases eq_or_lt_of_le (FF.1 g) with Z|Z
  · simp [←Z]
  · apply mul_nonneg Z.le
    apply supported_rawR_nonnegative
    · intro z
      exact event_nonneg _ (FF.2.2.1 g) _
    · exact categoryLaw_normalized p p0 p1 fine d b g
    · intro z
      exact event_nonneg _ (CC.2.2.1 (down g)) _
    · exact categoryLaw_normalized p p0 p1 coarse d b (down g)
    · intro z ZP
      obtain ⟨a,J,B⟩ := (categoryLaw_positive_iff p p0 p1 fine d b g z).mp ZP
      obtain ⟨V,U⟩ := (positive_common_support p p0 p1 fine d Z a).mp B
      have A : coarse a=down g := by rw [D,V]
      have C0 : 0<commonMass p coarse (down g) := A ▸ common_receipt_mass_positive_of_witness p p0 coarse a U
      exact (categoryLaw_positive_iff p p0 p1 coarse d b (down g) z).mpr
        ⟨a,J,(positive_common_support p p0 p1 coarse d C0 a).mpr ⟨A,U⟩⟩
end FranklV22YZExteriorS4IStar

#print axioms FranklV22YZExteriorS4IStar.actual_nested_rawR_nonnegative
