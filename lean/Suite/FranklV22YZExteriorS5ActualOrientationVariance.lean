import Suite.FranklV22YZExteriorS5ActualOrientationMix

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset Real Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5ActualOrientationCauchy
open FranklV22YZExteriorS5OriginalEntropyCurvature
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

/-- Actual combined history mass, shared present mass and both unnormalized
orientation masses. Accounts with no support do not contribute. -/
theorem actual_original_orientation_second_cauchy {k : ℕ}
    (p : A×A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (σ τ : Fin k→Fin 2) :
    let mass := fun h : Fin k→J=>∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
    let on := fun h : Fin k→J=>∑ r,gateHistoryWeight p receipt hist d gate r h
    let u := fun h=>1-on h/mass h
    let X := fun h=>orientationMass p receipt hist d gate om h σ
    let Y := fun h=>orientationMass p receipt hist d gate om h τ
    (∑ h,√(X h*Y h))^2 ≤ (∑ h,mass h*entropyWeight (u h)) *
      (∑ h,X h*Y h/(mass h*entropyWeight (u h))) := by
  dsimp only
  let M := fun h : Fin k→J=>∑ r,gateHistoryWeight p receipt hist d (fun _=>true) r h
  let N := fun h : Fin k→J=>∑ r,gateHistoryWeight p receipt hist d gate r h
  let u := fun h=>1-N h/M h
  let val := fun (h : Fin k→J) (o : Fin k→Fin 2)=>orientationMass p receipt hist d gate om h o
  let X := fun h=>val h σ
  let Y := fun h=>val h τ
  let f := fun h=>√(X h*Y h)/M h
  have P := common_law_exact_factor p receipt d p0 p1
  let q := commonLaw p receipt d
  have Q (r : R) := common_law_exact_factor (q r) hist d (P.2.2.1 r) (P.2.2.2.1 r)
  have W (g : R→Bool) (r : R) (h : Fin k→J) : 0≤gateHistoryWeight p receipt hist d g r h := by
    unfold gateHistoryWeight
    exact mul_nonneg (by split <;> first | exact P.1 r | exact le_rfl)
      (prod_nonneg fun a _=>(Q r).1 (h a))
  have M0 (h : Fin k→J) : 0≤M h := sum_nonneg fun r _=>W _ r h
  have N0 (h : Fin k→J) : 0≤N h := sum_nonneg fun r _=>W _ r h
  have NM (h : Fin k→J) : N h≤M h := by
    apply sum_le_sum
    intro r _
    unfold gateHistoryWeight
    by_cases H : gate r=true
    · simp [H]
    · simp only [if_neg H,Bool.true_eq,if_true,zero_mul]
      exact mul_nonneg (P.1 r) (prod_nonneg fun i _=>(Q r).1 (h i))
  have S (r : R) (h : J) (l : Fin 2) : sideMass (q r) hist d om h l∈Icc (0:ℝ) 1 :=
    ⟨event_nonneg _ ((Q r).2.2.1 h) _,event_le_one _ ((Q r).2.2.1 h) ((Q r).2.2.2.1 h) _⟩
  have B (h : Fin k→J) (o : Fin k→Fin 2) : val h o∈Icc (0:ℝ) (N h) := by
    constructor
    · exact sum_nonneg fun r _=>mul_nonneg (W _ r h) (prod_nonneg fun i _=>(S r (h i) (o i)).1)
    · apply sum_le_sum
      intro r _
      apply mul_le_of_le_one_right (W _ r h)
      exact Finset.prod_le_one (fun i _=>(S r (h i) (o i)).1) (fun i _=>(S r (h i) (o i)).2)
  have U (h : Fin k→J) : u h∈Icc (0:ℝ) 1 := by
    constructor
    · apply sub_nonneg.mpr
      rcases eq_or_lt_of_le (M0 h) with Z | Z
      · simp [←Z]
      · exact (div_le_iff₀ Z).mpr (by simpa using NM h)
    · exact sub_le_self _ (div_nonneg (N0 h) (M0 h))
  have Z (h : Fin k→J) (H : u h=1) : f h=0 := by
    by_cases C : M h=0
    · simp [f,C]
    · have D : N h/M h=0 := by
        change 1-N h/M h=1 at H
        linarith only [H]
      have E : N h=0 := (div_eq_zero_iff.mp D).resolve_right C
      have L : X h=0 := le_antisymm ((B h σ).2.trans_eq E) (B h σ).1
      simp [f,L]
  have H := original_orientation_dispersion_cauchy M u f M0 U Z
  have T (h : Fin k→J) : M h*f h=√(X h*Y h) := by
    by_cases E : M h=0
    · have L : X h=0 := le_antisymm ((B h σ).2.trans ((NM h).trans_eq E)) (B h σ).1
      simp [E,L,f]
    · change M h*(√(X h*Y h)/M h)=_
      rw [mul_comm,div_mul_cancel₀ _ E]
  have V (h : Fin k→J) :
      M h*(f h)^2/entropyWeight (u h)=X h*Y h/(M h*entropyWeight (u h)) := by
    by_cases E : M h=0
    · simp [E]
    · by_cases U0 : entropyWeight (u h)=0
      · simp [U0]
      · change M h*(√(X h*Y h)/M h)^2/entropyWeight (u h)=_
        rw [div_pow,Real.sq_sqrt (mul_nonneg (B h σ).1 (B h τ).1)]
        field_simp [E,U0]
        change M h * (X h * Y h) * (M h * entropyWeight (u h)) = _
        ring
  simp_rw [T,V] at H
  exact H

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_original_orientation_second_cauchy
