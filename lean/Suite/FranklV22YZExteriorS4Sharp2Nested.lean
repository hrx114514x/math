import Suite.FranklV22YZExteriorS4Sharp2Mixture
import Suite.FranklV22YZExteriorS4IStarLikelihoodNested

namespace FranklV22YZExteriorS4IStar
open Finset Real FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg)
open scoped BigOperators
open Classical
variable {Ω C G : Type*} [Fintype Ω] [Fintype C] [Fintype G]

theorem actual_S4_sharp2_nested_score (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→C) (fine : Ω→G) (down : G→C) (D : ∀ z,coarse z=down (fine z))
    (d : Ω) (cat : Ω→AB) (x y : C→ℝ)
    (X : ∀ a,x a∈Set.Icc (0:ℝ) 1) (Y : ∀ a,y a∈Set.Icc (0:ℝ) 1)
    (ProdQ : ∀ a,0<commonMass p coarse a→categoryLaw p coarse d cat a=FranklV22YZEndpointSharpActual.Q (x a) (y a)) :
    (∑ a,commonMass p coarse a*Jsharp2 (x a) (y a)) ≤
      ∑ g,commonMass p fine g*(rawPsi (categoryLaw p fine d cat g)+
        rawR (categoryLaw p fine d cat g) (categoryLaw p coarse d cat (down g))+2*KL (categoryLaw p fine d cat g) (categoryLaw p coarse d cat (down g))) := by
  classical
  let coarseMass := commonMass p coarse
  let fineMass := commonMass p fine
  let Q := categoryLaw p coarse d cat
  let P := categoryLaw p fine d cat
  let bill := fun a g=>rawPsi (P g)+rawR (P g) (Q a)+2*KL (P g) (Q a)
  have FNorm := common_law_exact_factor p fine d p0 p1
  have GNorm := common_law_exact_factor p coarse d p0 p1
  have W (a : C) : coarseMass a*Jsharp2 (x a) (y a)≤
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
      have prod := ProdQ a Z
      have L := actual_sharp2_le_mean_mixture (x a) (y a) (X a) (Y a) w P w0 w1
        (fun g j=>event_nonneg _ (FNorm.2.2.1 g) _) (categoryLaw_normalized p p0 p1 fine d cat)
        (fun z=>(Mean z).trans (congrFun prod z))
      rw [←prod] at L
      have B := mul_le_mul_of_nonneg_left L Z.le
      rw [mul_sum] at B
      exact B.trans_eq (sum_congr rfl (fun g _ => J g (bill a g)))
  change (∑ a,coarseMass a*Jsharp2 (x a) (y a))≤∑ g,fineMass g*bill (down g) g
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
#print axioms FranklV22YZExteriorS4IStar.actual_S4_sharp2_nested_score
