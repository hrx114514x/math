import Suite.PrattResumeLabelBoundarySmallMultipliers
import Suite.PrattResumeLabelCenteredBaseMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- The actual small-multiplier boundary diagonal is o(X (log X)^d)
uniformly in all normalized centered labels. -/
theorem pratt_label_centered_boundary_small_multipliers (B d δ : ℝ)
    (hB : 0≤B) (hd : 0<d) (hδ : 0<δ) :
    ∃ T : ℝ,1≤T ∧ ∀ (X : ℕ),0<X →
      let U := Real.log (X:ℝ)
      T≤U →
      ∀ (V : Finset (ℕ×ℕ)) (g : ℕ→ℝ) (c : ℝ),
        (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
        (∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧
          z.2≤2*X ∧ z.2∣z.1-1 ∧ z.2∉prattLabelSourceCutoff X ∧
          (((z.1-1)/z.2:ℕ):ℝ)≤U^B) →
        (∑ z∈V,prattLabelCentered g c z.2^2)≤δ*(X:ℝ)*U^d := by
  obtain ⟨K,hK,HK⟩:=pratt_label_boundary_small_multiplier_budget
  let C₀ := 2/Real.log 2+8
  let C := (2*C₀)^2
  let E := C*K*(1+2*B/d)
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  have hC : 0≤C := sq_nonneg _
  have hE : 0≤E := by unfold E; positivity
  have hF₁ : Tendsto (fun U : ℝ=>E*U^(-(d/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0<d/2)).const_mul E
  have hF₂ : Tendsto (fun U : ℝ=>(2*C)*(U^(B+2)*Real.exp (-U))) atTop (𝓝 0) := by
    have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B+2) 1 (by norm_num)
    simpa only [neg_one_mul,mul_one,mul_zero] using H.const_mul (2*C)
  obtain ⟨T₁,hT₁⟩:=eventually_atTop.mp (hF₁.eventually (eventually_lt_nhds (show 0<δ/2 by positivity)))
  obtain ⟨T₂,hT₂⟩:=eventually_atTop.mp (hF₂.eventually (eventually_lt_nhds (show 0<δ/2 by positivity)))
  let T := max 256 (max T₁ T₂)
  refine ⟨T,(by norm_num : (1:ℝ)≤256).trans (le_max_left _ _),?_⟩
  intro X hX
  dsimp only
  intro hUX V g c hg hc hV
  let U := Real.log (X:ℝ)
  let L := min ⌊U^B⌋₊ (prattLabelLargeMultiplierCut X)
  let Y := prattLabelCentered g c
  have hU : 256≤U := (le_max_left _ _).trans hUX
  have hu₀ : 0<U := by linarith
  have hu₁ : 1≤U := by linarith
  have hX₀ : (0:ℝ)<X := by exact_mod_cast hX
  have hExp : Real.exp U=(X:ℝ) := Real.exp_log hX₀
  have hF : 1≤U^B := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hu₁ hB
  have hL : 0<L := by
    obtain ⟨_,hm,_,_,_,_⟩:=pratt_label_large_multiplier_scale X hU
    exact lt_min (Nat.floor_pos.mpr hF) hm
  have hL₀ : (0:ℝ)<L := by exact_mod_cast hL
  have hLpoly : (L:ℝ)≤U^B :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (Real.rpow_nonneg hu₀.le _))
  have hLogL : Real.log (L:ℝ)≤B*Real.log U := by
    have H := Real.log_le_log hL₀ hLpoly
    rwa [Real.log_rpow hu₀] at H
  have hLLog : Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hX₀.ne']
    change Real.log 2+U≤2*U
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hBound (z : ℕ×ℕ) (hz : z∈V) : Y z.2^2≤C*U^2 := by
    have H := hV z hz
    have hP := H.2.2.2.1
    have HH := pratt_label_centered_actual_pointwise g c hg hc z.2 hP
    have HLog := Real.log_le_log (by exact_mod_cast hP.pos)
      (by exact_mod_cast H.2.2.2.2.1 : (z.2:ℝ)≤((2*X:ℕ):ℝ))
    have hY : |Y z.2|≤C₀*(2*U) := HH.trans
      (mul_le_mul_of_nonneg_left (HLog.trans hLLog) hC₀.le)
    have H₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤C₀*(2*U))).mpr hY
    rw [sq_abs] at H₂
    exact H₂.trans_eq (by unfold C; ring)
  have hSmall :
      (∑ z∈V,Y z.2^2) ≤ (C*U^2)*(K*(X:ℝ)/U^2*(1+Real.log (L:ℝ))+2*L) := by
    apply HK X L hU hL (min_le_right _ _) V (fun r=>Y r^2) (C*U^2) (by positivity) (fun _=>sq_nonneg _)
    intro z hz
    obtain ⟨hp,hp₁,hp₂,hq,hq₂,hD,hCut,hM⟩:=hV z hz
    let m := (z.1-1)/z.2
    have hEq : z.2*m+1=z.1 := by
      unfold m
      rw [Nat.mul_comm,Nat.div_mul_cancel hD,Nat.sub_add_cancel hp.one_lt.le]
    have hm : 0<m := by
      by_contra H
      have H₀ : m=0 := Nat.eq_zero_of_not_pos H
      rw [H₀,mul_zero,zero_add] at hEq
      exact hp.ne_one hEq.symm
    have HM : m≤prattLabelLargeMultiplierCut X := pratt_label_actual_large_multiplier X z.2 m hq hCut hm (hEq ▸ hp₂)
    exact ⟨hp,hp₁,hp₂,hq,hq₂,hD,le_min (Nat.le_floor hM) HM,hBound z hz⟩
  have hOne : 1≤U^(d/2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hu₁ (by positivity : 0≤d/2)
  have hMain :
      C*K*(1+B*Real.log U)≤(δ/2)*U^d := by
    have H := Real.log_le_rpow_div hu₀.le (by positivity : 0<d/2)
    have HH : 1+B*Real.log U≤(1+2*B/d)*U^(d/2) := by
      have H₀ := mul_le_mul_of_nonneg_left H hB
      calc
        _ ≤ U^(d/2)+B*(U^(d/2)/(d/2)) := add_le_add hOne H₀
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left HH (by positivity)).trans ?_
    rw [show C*K*((1+2*B/d)*U^(d/2))=E*U^(d/2) by unfold E; ring]
    have H' := mul_le_mul_of_nonneg_right
      (hT₁ U (((le_max_left _ _).trans (le_max_right _ _)).trans hUX)).le
      (Real.rpow_nonneg hu₀.le d)
    rwa [mul_assoc,←Real.rpow_add hu₀,show -(d/2)+d=d/2 by ring] at H'
  have hSecond : 2*C*U^2*L≤(δ/2)*(X:ℝ)*U^d := by
    have HD : 1≤U^d := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hu₁ hd.le
    have HH := mul_le_mul_of_nonneg_right
      (hT₂ U (((le_max_right _ _).trans (le_max_right _ _)).trans hUX)).le (Real.exp_pos U).le
    have HE : Real.exp (-U)*Real.exp U=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [show (2*C)*(U^(B+2)*Real.exp (-U))*Real.exp U=
      (2*C)*U^(B+2)*(Real.exp (-U)*Real.exp U) by ring,HE,mul_one,hExp] at HH
    calc
      _ ≤ 2*C*U^2*U^B := mul_le_mul_of_nonneg_left hLpoly (by positivity)
      _ = (2*C)*U^(B+2) := by
        rw [mul_assoc,←Real.rpow_natCast U 2,←Real.rpow_add hu₀]
        congr 2
        ring
      _ ≤ (δ/2)*(X:ℝ) := HH
      _ ≤ _ := le_mul_of_one_le_right (by positivity) HD
  refine hSmall.trans ?_
  calc
    _ = (X:ℝ)*(C*K*(1+Real.log (L:ℝ)))+2*C*U^2*L := by field_simp [hu₀.ne'] <;> ring
    _ ≤ (X:ℝ)*(C*K*(1+B*Real.log U))+2*C*U^2*L := add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith : 1+Real.log (L:ℝ)≤1+B*Real.log U) (by positivity)) hX₀.le) _
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hMain hX₀.le) hSecond).trans_eq (by ring)

#print axioms pratt_label_centered_boundary_small_multipliers
end
end Pratt
