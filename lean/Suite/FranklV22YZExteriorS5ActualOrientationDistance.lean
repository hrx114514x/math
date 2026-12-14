import Suite.FranklV22YZExteriorS5ActualOrientationSymmetry
import Suite.FranklV22YZExteriorS5ActualMomentFloors

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorActualMarkedMoments
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

def differingCount {k : ℕ} (σ τ : Fin k→Fin 2) : ℕ :=
  (univ.filter fun a=>σ a≠τ a).card

private theorem orientation_product {k : ℕ} (σ τ : Fin k→Fin 2) (a b : ℝ) :
    (∏ i,if σ i=τ i then a else b)=a^(k-differingCount σ τ)*b^differingCount σ τ := by
  classical
  let t : Finset (Fin k) := univ.filter fun i=>σ i≠τ i
  have T : t ⊆ univ := subset_univ t
  let f := fun i : Fin k=>if σ i=τ i then a else b
  have J : (∏ i∈t,f i)=b^t.card := by
    rw [←prod_const]
    exact prod_congr rfl (fun i H=>if_neg (mem_filter.mp H).2)
  have L : (∏ i∈univ\t,f i)=a^(k-t.card) := by
    have N : (univ\t).card=k-t.card := by simpa using card_sdiff T
    rw [←N]
    rw [←prod_const]
    exact prod_congr rfl (fun i H=>if_pos (by
      have V := (mem_sdiff.mp H).2
      simpa [t] using V))
  have G := prod_sdiff T (f:=f)
  change (∏ i,f i)=a^(k-t.card)*b^t.card
  rw [←G,L,J]

/-- True S5 moment for a specified pair of orientations; it preserves the
original receipt gate, the actual history law and every differing slot. -/
theorem actual_original_orientation_distance_bound {k : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z) (σ τ : Fin k→Fin 2) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let q := commonLaw w receipt d
    let s := fun r=>splitMean (q r) hist d om
    let g := fun r=>gramMean (q r) hist d om
    let m := differingCount σ τ
    (∑ r,(if gate r then commonMass w receipt r else 0)*(s r/2)^(k-m)*(g r)^m) ≤
      ∑ h,√(orientationMass w receipt hist d gate om h σ *
            orientationMass w receipt hist d gate om h τ) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w receipt d
  let s := fun r=>splitMean (q r) hist d om
  let g := fun r=>gramMean (q r) hist d om
  let m := differingCount σ τ
  let wt := fun r=>if gate r then commonMass w receipt r else 0
  let f := fun r i=>∑ h,commonMass (q r) hist h*√(
    sideMass (q r) hist d om h (σ i)*sideMass (q r) hist d om h (τ i))
  have C := actual_orientation_history_cauchy w (fun z=>mul_nonneg (p0 _) (p0 _))
    (om_pair_law_normalized p p1) receipt hist d gate om σ τ
  change (∑ r,wt r*(∏ i,f r i))≤_ at C
  have E (r : R) : wt r*(s r/2)^(k-m)*(g r)^m=wt r*(∏ i,f r i) := by
    have W := (common_law_exact_factor w receipt d (fun z=>mul_nonneg (p0 _) (p0 _))
      (om_pair_law_normalized p p1)).1 r
    rcases eq_or_lt_of_le W with Z | P
    · simp [wt,←Z]
    · have F (i : Fin k) : f r i=(if σ i=τ i then s r/2 else g r) :=
        actual_original_orientation_axis p p0 p1 receipt hist d om r Symm P _ _
      simp_rw [F,orientation_product σ τ]
      change wt r*(s r/2)^(k-m)*(g r)^m=wt r*((s r/2)^(k-m)*(g r)^m)
      ring
  change (∑ r,wt r*(s r/2)^(k-m)*(g r)^m)≤_
  simp_rw [E]
  exact C

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_orientation_distance_bound
