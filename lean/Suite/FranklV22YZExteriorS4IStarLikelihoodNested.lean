import Suite.FranklV22YZExteriorS4IStarLikelihoodMix
import Suite.FranklV22YZExteriorLiteralConditionalCategory

namespace FranklV22YZExteriorS4IStar
open Finset Real FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open scoped BigOperators
open Classical
variable {Ω C G B : Type*} [Fintype Ω] [Fintype C] [Fintype G] [Fintype B]

private theorem categoryMass_eq_joint_sum (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (obs : Ω→C) (r : C) (d : Ω) (cat : Ω→B) (j : B) :
    commonMass p obs r*categoryLaw p obs d cat r j =
      ∑ z,if cat z=j then commonJoint p obs r z else 0 := by
  classical
  unfold categoryLaw oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases V : cat z=j
  · simpa only [if_pos V] using (common_law_exact_factor p obs d p0 p1).2.2.2.2.1 r z
  · simp [V]

theorem actual_nested_category_mass_tower (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z)) (d : Ω)
    (cat : Ω→B) (c : C) (j : B) :
    (∑ g,if down g=c then commonMass p fine g*categoryLaw p fine d cat g j else 0) =
      commonMass p coarse c*categoryLaw p coarse d cat c j := by
  classical
  simp_rw [categoryMass_eq_joint_sum p p0 p1]
  have E (g : G) : (if down g=c then ∑ z,if cat z=j then commonJoint p fine g z else 0 else 0)=
      ∑ z,if down g=c ∧ cat z=j then commonJoint p fine g z else 0 := by
    by_cases T : down g=c <;> simp [T]
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (fine z)]
  · by_cases V : cat z=j <;> simp [commonJoint,D z,V]
  · intro g _ F
    simp [commonJoint,F.symm]
  · simp

theorem actual_nested_mass_tower (p : Ω→ℝ)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z)) (c : C) :
    (∑ g,if down g=c then commonMass p fine g else 0)=commonMass p coarse c := by
  classical
  unfold commonMass
  have H (g : G) : (if down g=c then ∑ z,commonJoint p fine g z else 0)=
      ∑ z,if down g=c then commonJoint p fine g z else 0 := by by_cases T : down g=c <;> simp [T]
  simp_rw [H]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (fine z)]
  · simp [commonJoint,D z]
  · intro g _ F
    simp [commonJoint,F.symm]
  · simp

theorem actual_S4_likelihood_nested_score (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z))
    (d : Ω) (cat : Ω→AB) (c : ℝ) (C0 : 0<c) :
    (∑ a,commonMass p coarse a*likelihoodSharp (categoryLaw p coarse d cat a) c) ≤
      ∑ g,commonMass p fine g*(rawPsi (categoryLaw p fine d cat g)+
        2*(1+c)*KL (categoryLaw p fine d cat g) (categoryLaw p coarse d cat (down g))) := by
  classical
  let coarseMass := commonMass p coarse
  let fineMass := commonMass p fine
  let Q := categoryLaw p coarse d cat
  let P := categoryLaw p fine d cat
  let bill := fun a g=>rawPsi (P g)+2*(1+c)*KL (P g) (Q a)
  have FNorm := common_law_exact_factor p fine d p0 p1
  have GNorm := common_law_exact_factor p coarse d p0 p1
  have W (a : C) : coarseMass a*likelihoodSharp (Q a) c≤
      ∑ g,if down g=a then fineMass g*bill a g else 0 := by
    have A0 : 0 ≤ coarseMass a := GNorm.1 a
    have ft : (∑ g,if down g=a then fineMass g else 0) = coarseMass a := actual_nested_mass_tower p coarse fine down D a
    rcases eq_or_lt_of_le A0 with Z|Z
    · have M (g : G) (E : down g=a) : fineMass g=0 := by
        apply le_antisymm _ (FNorm.1 g)
        have L := single_le_sum (s:=univ) (f:=fun g=>if down g=a then fineMass g else 0)
          (fun j _=>by by_cases H : down j=a <;> simp only [H,if_true,if_false,le_refl]; exact FNorm.1 j) (mem_univ g)
        change (if down g=a then fineMass g else 0) ≤ (∑ j,if down j=a then fineMass j else 0) at L
        rw [if_pos E,ft,←Z] at L
        exact L
      rw [←Z,zero_mul]
      have H : (∑ g,if down g=a then fineMass g*bill a g else 0)=0 := by
        apply sum_eq_zero
        intro g _
        by_cases E : down g=a <;> simp [E,M]
      rw [H]
    · let w := fun g=>if down g=a then fineMass g/coarseMass a else 0
      have w0 (g : G) : 0≤w g := by
        unfold w
        split
        · exact div_nonneg (FNorm.1 g) Z.le
        · exact le_rfl
      have J (g : G) (s : ℝ) : coarseMass a*(w g*s)=if down g=a then fineMass g*s else 0 := by
        unfold w
        by_cases E : down g=a
        · rw [if_pos E,if_pos E,←mul_assoc,mul_comm (coarseMass a),div_mul_cancel₀ _ Z.ne']
        · simp [E]
      have w1 : ∑ g,w g=1 := by
        have S := congrArg (fun v=>v/coarseMass a) ft
        dsimp only at S
        rw [div_self Z.ne',sum_div] at S
        rw [←S]
        apply sum_congr rfl
        intro g _
        by_cases E : down g=a <;> simp [w,E]
      have Mean (j : AB) : ∑ g,w g*P g j=Q a j := by
        have H := actual_nested_category_mass_tower p p0 p1 coarse fine down D d cat a j
        apply (mul_left_cancel₀ Z.ne')
        rw [mul_sum]
        exact (sum_congr rfl (fun g _ => J g (P g j))).trans H
      have L := actual_S4_likelihood_score_mixture (Q a) w P c w0 w1
        (fun g j=>event_nonneg _ (FNorm.2.2.1 g) _) (categoryLaw_normalized p p0 p1 fine d cat)
        (fun j=>event_nonneg _ (GNorm.2.2.1 a) _) (categoryLaw_normalized p p0 p1 coarse d cat a) C0 Mean
      have B := mul_le_mul_of_nonneg_left L Z.le
      rw [mul_sum] at B
      exact B.trans_eq (sum_congr rfl (fun g _ => J g (bill a g)))
  change (∑ a,coarseMass a*likelihoodSharp (Q a) c)≤∑ g,fineMass g*bill (down g) g
  apply (sum_le_sum (fun a _=>W a)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  rw [sum_eq_single (down g)]
  · simp
  · intro a _ E
    simp [E.symm]
  · simp

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S4_likelihood_nested_score
