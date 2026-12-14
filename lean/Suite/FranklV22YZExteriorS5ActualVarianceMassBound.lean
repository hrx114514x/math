import Suite.FranklV22YZExteriorS5ActualOrientationFloorsIntegrated

namespace FranklV22YZExteriorS5ActualOrientationMix
open Real Finset Set FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS5OriginalEntropyCurvature
open FranklV22YZExteriorS5ActualOrientationMoments
open FranklV22YZExteriorActualMarkedMoments
open scoped BigOperators
open Classical
variable {A R J : Type*} [Fintype A] [Fintype R] [Fintype J]

private theorem entropyWeight_upper_original {u : ℝ} (U : u∈Icc (0:ℝ) 1) :
    entropyWeight u≤1/4 ∧ entropyWeight u≤1-u := by
  unfold entropyWeight
  by_cases D : u≤1/2
  · rw [if_pos D]
    exact ⟨le_rfl,by linarith only [D]⟩
  · rw [if_neg D]
    exact ⟨by nlinarith only [sq_nonneg (u-1/2)],
      mul_le_of_le_one_left (sub_nonneg.mpr U.2) U.2⟩

theorem actual_S5_receipt_variance_budget_upper {n : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (receipt : A×A→R) (hist : A×A→J) (d : A×A) (gate : R→Bool) (om : A→Bool)
    (T : ∀ z,gate (receipt z)= !(om z.1 && om z.2)) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let m := oneReturnEvent p (fun z=>om z=true)
    actualPairVarianceBudget (n:=n) w receipt hist d gate ≤ min (1/4) (1-m^2) := by
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let m := oneReturnEvent p (fun z=>om z=true)
  let Full := fun h : Fin n→J=>∑ r,gateHistoryWeight w receipt hist d (fun _=>true) r h
  let On := fun h : Fin n→J=>∑ r,gateHistoryWeight w receipt hist d gate r h
  let u := fun h=>1-On h/Full h
  change (∑ h,Full h*entropyWeight (u h))≤min (1/4) (1-m^2)
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 := om_pair_law_normalized p p1
  have W := originalReturnedLaw_normalized (n:=n) w W0 W1 receipt d
  have F := common_law_exact_factor w receipt d W0 W1
  let q := commonLaw w receipt d
  have H (r : R) := common_law_exact_factor (q r) hist d (F.2.2.1 r) (F.2.2.2.1 r)
  have total (g : R→Bool) :
      (∑ h : Fin n→J,∑ r,gateHistoryWeight w receipt hist d g r h) =
       ∑ r,if g r then commonMass w receipt r else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    unfold gateHistoryWeight
    rw [←mul_sum,←Fintype.prod_sum]
    have E : (∏ _ : Fin n,∑ v,commonMass (q r) hist v)=1 := by simp [(H r).2.1]
    rw [show (∏ _ : Fin n,∑ v,commonMass (commonLaw w receipt d r) hist v)=1 from E,mul_one]
  have F1 : ∑ h,Full h=1 := by
    unfold Full
    rw [total]
    simpa using F.2.1
  have N1 : ∑ h,On h=1-m^2 := by
    unfold On
    rw [total]
    exact (actual_original_dispersion_denominator p p0 p1 receipt hist d om gate T).1
  have F0 (h : Fin n→J) : 0≤Full h := by
    unfold Full
    rw [actual_joint_gate_history_mass]
    exact event_nonneg _ W.1 _
  have N0 (h : Fin n→J) : 0≤On h := by
    unfold On
    rw [actual_joint_gate_history_mass]
    exact event_nonneg _ W.1 _
  have NF (h : Fin n→J) : On h≤Full h := by
    unfold Full On
    rw [actual_joint_gate_history_mass,actual_joint_gate_history_mass]
    exact event_mono _ W.1 _ _ (fun z H=>⟨rfl,H.2⟩)
  have U (h : Fin n→J) : u h∈Icc (0:ℝ) 1 := by
    constructor
    · apply sub_nonneg.mpr
      rcases eq_or_lt_of_le (F0 h) with Z|Z
      · simp [←Z]
      · exact (div_le_iff₀ Z).2 (by simpa using NF h)
    · exact sub_le_self _ (div_nonneg (N0 h) (F0 h))
  refine le_min ?_ ?_
  · have H := sum_le_sum (s:=univ) (fun h _=>
       mul_le_mul_of_nonneg_left (entropyWeight_upper_original (U h)).1 (F0 h))
    rw [←sum_mul,F1,one_mul] at H
    exact H
  · have H (h : Fin n→J) : Full h*entropyWeight (u h)≤On h := by
      apply (mul_le_mul_of_nonneg_left (entropyWeight_upper_original (U h)).2 (F0 h)).trans_eq
      change Full h*(1-(1-On h/Full h))=On h
      rw [sub_sub_cancel]
      rcases eq_or_lt_of_le (F0 h) with Z|Z
      · have N : On h=0 := le_antisymm ((NF h).trans_eq Z.symm) (N0 h)
        simp [N]
      · rw [mul_comm,div_mul_cancel₀ _ Z.ne']
    exact (sum_le_sum fun h _=>H h).trans_eq N1

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_S5_receipt_variance_budget_upper
