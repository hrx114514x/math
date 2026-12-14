import Mathlib.Tactic
open scoped BigOperators
namespace FranklV22YZExteriorPlaneLift
open Finset

/-- Perspective tangent valid also on the closed zero-denominator face,
where the lower-band mass must vanish. -/
theorem gate_support (Gp Gm a b c : ℝ) (ha : a≤1) (hz : a=1 → Gm=0) :
    2*b*Gp+2*c*Gm+c^2*a-b^2-c^2 ≤ Gp^2+Gm^2/(1-a) := by
  by_cases H : a=1
  · rw [H,hz H]
    nlinarith [sq_nonneg (Gp-b)]
  · have h : 0<1-a := sub_pos.mpr (lt_of_le_of_ne ha H)
    have J := (le_div_iff₀ h).2 (show (2*c*Gm+c^2*a-c^2)*(1-a) ≤ Gm^2 by
      nlinarith [sq_nonneg (Gm-c*(1-a))])
    nlinarith [sq_nonneg (Gp-b)]

theorem cubic_support (x a : ℝ) (hx : 0≤x) (ha : 0≤a) :
    3*a^2*x-2*a^3 ≤ x^3 := by
  have H := mul_nonneg (sq_nonneg (x-a)) (by linarith : 0≤x+2*a)
  nlinarith

theorem square_support (x a : ℝ) : 2*a*x-a^2 ≤ x^2 := by
  nlinarith [sq_nonneg (x-a)]

theorem capped_average_le_peak {I : Type*} [Fintype I] (w s : I→ℝ) (P : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i ≤ 1) (hp : 0≤P) (hs : ∀ i,s i≤P) :
    ∑ i,w i*s i ≤ P := by
  calc
    _ ≤ ∑ i,w i*P := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i))
    _ = _ * P := by rw [sum_mul]
    _ ≤ _ := mul_le_of_le_one_left hp hW

/-- Literal finite gate/endpoint/mark multiplier tangent mechanism of
YZ (B.7), before inserting the particular eight moment deviations.
The gate threshold and anchors are independent for each row. -/
theorem source_dual_plane {G J M Dm : Type*} [Fintype G] [Fintype J] [Fintype M] [Fintype Dm]
    (P DF m s ρ τ δG δD δJ J0 Peak : ℝ)
    (gateWeights Gp Gm ap b c : G→ℝ)
    (endWeights anchors : J→ℝ)
    (markWeights ell L0 k dead : M→ℝ)
    (momentWeights deviations : Dm→ℝ)
    (hP : 0≤P) (hδJ : 0≤δJ) (hPeak : 0≤Peak)
    (hgw : ∀ i,0≤gateWeights i) (heW : ∀ j,0≤endWeights j)
    (hmW : ∀ i,0≤markWeights i) (hdW : ∀ i,0≤momentWeights i)
    (hGate : ∀ i,(Gp i)^2+(Gm i)^2/(1-ap i)≤P)
    (hA : ∀ i,ap i≤1) (hZ : ∀ i,ap i=1 → Gm i=0)
    (hBudget : ∑ i,gateWeights i ≤ ρ+δG*(∑ j,endWeights j))
    (heFit : ∑ j,endWeights j≤1) (hmFit : ∑ i,markWeights i≤1)
    (hEll : ∀ i,0≤ell i) (hL : ∀ i,0≤L0 i) (hk : ∀ i,0≤k i)
    (hMark : ∀ i,k i*(ell i)^3-dead i≤Peak)
    (hDev : ∀ i,deviations i≤0) :
    -DF+τ*(m-s)+
      (∑ i,gateWeights i*(2*b i*Gp i+2*c i*Gm i+(c i)^2*ap i-(b i)^2-(c i)^2))+
      (∑ j,endWeights j*(-δD*DF+δJ*(2*anchors j*J0-(anchors j)^2)))+
      (∑ i,markWeights i*(k i*(3*(L0 i)^2*ell i-2*(L0 i)^3)-dead i))+
      (∑ i,momentWeights i*deviations i) ≤
    ρ*P-DF+τ*(m-s)+max 0 (δG*P-δD*DF+δJ*J0^2)+Peak := by
  have hGs : (∑ i,gateWeights i*(2*b i*Gp i+2*c i*Gm i+(c i)^2*ap i-(b i)^2-(c i)^2))
      ≤ (ρ+δG*(∑ j,endWeights j))*P := by
    calc
      _ ≤ ∑ i,gateWeights i*P := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          ((gate_support _ _ _ _ _ (hA i) (hZ i)).trans (hGate i)) (hgw i))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hBudget hP
  have hEs : (∑ j,endWeights j*(-δD*DF+δJ*(2*anchors j*J0-(anchors j)^2)))
      ≤ (∑ j,endWeights j)*(-δD*DF+δJ*J0^2) := by
    rw [sum_mul]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (square_support _ _) hδJ) _) (heW j))
  have hMs : (∑ i,markWeights i*(k i*(3*(L0 i)^2*ell i-2*(L0 i)^3)-dead i))≤Peak :=
    capped_average_le_peak _ _ _ hmW hmFit hPeak (fun i =>
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (cubic_support _ _ (hEll i) (hL i)) (hk i)) _).trans (hMark i))
  have hDs : (∑ i,momentWeights i*deviations i)≤0 :=
    sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hdW i) (hDev i))
  have hEnd : (∑ j,endWeights j)*(δG*P-δD*DF+δJ*J0^2)
      ≤ max 0 (δG*P-δD*DF+δJ*J0^2) := by
    by_cases H : 0≤δG*P-δD*DF+δJ*J0^2
    · rw [max_eq_right H]
      exact mul_le_of_le_one_left H heFit
    · rw [max_eq_left (le_of_not_ge H)]
      exact mul_nonpos_of_nonneg_of_nonpos (sum_nonneg (fun j _ => heW j)) (le_of_not_ge H)
  linarith only [hGs,hEs,hMs,hDs,hEnd]
end FranklV22YZExteriorPlaneLift
#print axioms FranklV22YZExteriorPlaneLift.source_dual_plane
