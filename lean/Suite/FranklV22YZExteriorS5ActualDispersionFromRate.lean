import Suite.FranklV22YZExteriorS5OriginalRateBandPhysical
import Suite.FranklV22YZExteriorS5OriginalDispersionMonotone
import Suite.FranklV22YZExteriorS5ActualVarianceMassBound

namespace FranklV22YZExteriorS5ActualOrientationMix
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg event_le_one)
open FranklV22YZExteriorS5OriginalRateHellinger (actual_original_rate_band_B_star actual_original_receipt_arm_swap)
open FranklV22YZExteriorActualPhysicalMarkedReceipt (finiteReceipt)
open FranklV22YZExteriorActualPhysicalOverflowBudget (physicalν PhysicalReceipt)
open scoped BigOperators
open Classical
variable {A R J P : Type*} [Fintype A] [Fintype R] [Fintype J] [Fintype P]

/-- S5 two-return substitution of any true positive site-rate floor,
in the source product form that avoids division by the variance budget. -/
theorem actual_two_return_S5_rate_floor {p : A→ℝ}
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z) (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin 2→A×A)) (b : Fin 2) (L : ℝ)
    (L0 : 0<L) (E : L≤siteGeomMean p receipt hist d gate om) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let ρ := actualPairVarianceBudget (n:=2) w receipt hist d gate
    2*(L^2/((1-m)^2+2*L))^2 ≤ ρ*originalCurvatureGap w receipt hist d gate om d0 b := by
  dsimp only
  let m := oneReturnEvent p (fun a=>om a=true)
  have M0 : 0≤m := event_nonneg p p0 _
  have M1 : m≤1 := event_le_one p p0 p1 _
  have K : 0≤1-m^2 := sub_nonneg.mpr (by nlinarith only [mul_le_of_le_one_right M0 M1,M1])
  have G := original_orientation_floor_monotone (k:=(1-m)^2) (p:=1-m^2) (sq_nonneg _) K L0.le E
  have H := actual_two_return_S5_retained_dispersion p p0 p1 receipt hist d gate om Symm T d0 b (L0.trans_le E)
  exact (mul_le_mul_of_nonneg_left G.1 (by norm_num)).trans H

theorem actual_three_return_S5_rate_floor {p : A→ℝ}
    (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (Symm : ∀ z,receipt z.swap=receipt z) (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2))
    (d0 : R×(Fin 3→A×A)) (b : Fin 3) (L : ℝ)
    (L0 : 0<L) (E : L≤siteGeomMean p receipt hist d gate om) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let ρ := actualPairVarianceBudget (n:=3) w receipt hist d gate
    8*(L^3/((1-m)^2+2*L)^2)^2+
        4*(L^3/((1-m^2)*((1-m)^2+2*L)))^2 ≤
      ρ*originalCurvatureGap w receipt hist d gate om d0 b := by
  dsimp only
  let m := oneReturnEvent p (fun a=>om a=true)
  have M0 : 0≤m := event_nonneg p p0 _
  have M1 : m≤1 := event_le_one p p0 p1 _
  have K : 0≤1-m^2 := sub_nonneg.mpr (by nlinarith only [mul_le_of_le_one_right M0 M1,M1])
  have G := original_orientation_floor_monotone (k:=(1-m)^2) (p:=1-m^2) (sq_nonneg _) K L0.le E
  have H := actual_three_return_S5_retained_dispersion p p0 p1 receipt hist d gate om Symm T d0 b (L0.trans_le E)
  exact (add_le_add (mul_le_mul_of_nonneg_left G.2.1 (by norm_num))
    (mul_le_mul_of_nonneg_left G.2.2 (by norm_num))).trans H

/-- Exact released certificate for the original two/three-return S5
retained dispersion with genuine band β and genuine ν. No caller supplies
a surrogate rate prediction or a receipt-information premise. -/
theorem actual_original_S5_rate_dispersion {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (B : P→P→Prop) (K : ℝ) (K0 : 0≤K) :
    let om := fun z=> !(X z i)
    let x := fun a=>forecast p pre om a
    let B0 := ∑ c : P×P×Bool,if c.2.2=true ∧ B c.1 c.2.1 then
       (prefixMass p pre c.1*prefixMass p pre c.2.1)*
         √(x c.1*(1-x c.1)*x c.2.1*(1-x c.2.1)) else 0
    let L := B0-K*physicalν p pre H X d i
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun a=>om a=true)
    let rc := finiteReceipt H X
    let hist := fun z : A×A=>(pre z.1,pre z.2)
    let gate := fun r : PhysicalReceipt M N=>r.2 i
    (∀ a b,B a b→ x a∈Ioo (0:ℝ) 1 ∧ x b∈Ioo (0:ℝ) 1 ∧
      √(x b*(1-x a)/(1-x a*x b))/√(x a*(1-x b)/(1-x a*x b))≤K ∧
      √(x a*(1-x b)/(1-x a*x b))/√(x b*(1-x a)/(1-x a*x b))≤K) →
    0<L →
      (∀ d0 b,2*(L^2/((1-m)^2+2*L))^2 ≤
        actualPairVarianceBudget (n:=2) w rc hist d gate *
          originalCurvatureGap (n:=2) w rc hist d gate om d0 b) ∧
      (∀ d0 b,8*(L^3/((1-m)^2+2*L)^2)^2+
          4*(L^3/((1-m^2)*((1-m)^2+2*L)))^2 ≤
        actualPairVarianceBudget (n:=3) w rc hist d gate *
          originalCurvatureGap (n:=3) w rc hist d gate om d0 b) := by
  dsimp only
  intro Fit L0
  let om := fun z=> !(X z i)
  let rc := finiteReceipt H X
  let hist := fun z : A×A=>(pre z.1,pre z.2)
  let gate := fun r : PhysicalReceipt M N=>r.2 i
  have S := actual_original_receipt_arm_swap H X
  have T (z : A×A) : gate (rc z)= !(om z.1 && om z.2) := by
    change (X z.1 i || X z.2 i) = !(!(X z.1 i) && !(X z.2 i))
    cases A : X z.1 i <;> cases B : X z.2 i <;> rfl
  have E := actual_original_rate_band_B_star p p0 p1 pre H X d i B K K0 Fit
  constructor
  · intro d0 b
    exact actual_two_return_S5_rate_floor p0 p1 rc hist d gate om S T d0 b _ L0 E
  · intro d0 b
    exact actual_three_return_S5_rate_floor p0 p1 rc hist d gate om S T d0 b _ L0 E

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_S5_rate_dispersion
