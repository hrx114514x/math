import Suite.PrattResumeLabelActualDeficitLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Sharp lower edge of the original log-log missing-mass normalization,
uniform over every actual prime tree in the source prefix. -/
theorem pratt_labels_actual_deficit_liminf (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ u : ℝ in atTop, ∀ p : ℕ,p.Prime → (p:ℝ)≤Real.exp u →
        1-ε ≤ Real.log u*prattActualMissingMass c p := by
  obtain ⟨c,hC,hSum,hTc,K,hK,HK⟩:=pratt_labels_actual_deficit_lower H
  refine ⟨c,hTc,?_⟩
  intro ε hε
  let η := ε/4
  let R := 1+η
  let D := 2/Real.log 2
  have hη : 0<η := by unfold η; positivity
  have hR : 1≤R := by unfold R; linarith
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hD : 0≤D := by unfold D; positivity
  have H₁ : Tendsto (fun u : ℝ=>K*(Real.log u)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop).const_mul K
  have H₂ : Tendsto (fun u : ℝ=>(D/R)*u^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hη).const_mul (D/R)
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    H₁.eventually (eventually_lt_nhds (show 0<ε/4 by positivity)),
    H₂.eventually (eventually_lt_nhds (show 0<ε/4 by positivity))] with u hu hU h₁ h₂
  intro p hp hpB
  let L := Real.log u
  let z := u^R
  have hu₀ : 0<u := by linarith
  have hu₁ : 1≤u := by linarith
  have hL : 0<L := by unfold L; linarith
  have hz : u≤z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu₁ hR
  have hZ₀ : 0<z := hu₀.trans_le hz
  have hZ : 3≤z := by linarith
  have hLog : Real.log z=R*L := Real.log_rpow hu₀ _
  have hRLog : L≤R*L := le_mul_of_one_le_left hL.le hR
  have hs : 1≤Real.log z := by rw [hLog]; exact hU.trans hRLog
  have Hp := HK p z hp hZ hs
  rw [hLog] at Hp
  have HP := mul_le_mul_of_nonneg_left Hp hL.le
  have hLead : L*(1/(R*L))=1/R := by field_simp [hL.ne',hR₀.ne'] <;> ring
  have hErr : L*(K*(R*L)^(-(5/4):ℝ))≤K*L^(-(1/4):ℝ) := by
    have H := Real.rpow_le_rpow_of_nonpos hL hRLog (by norm_num : (-(5/4):ℝ)≤0)
    calc
      _ ≤ L*(K*L^(-(5/4):ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hK.le) hL.le
      _ = K*(L*L^(-(5/4):ℝ)) := by ring
      _ = _ := by
        congr 1
        calc
          _ = L^(1:ℝ)*L^(-(5/4):ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hL]; congr 1 <;> ring
  have hSup : L*(D*Real.log (p:ℝ)/(z*(R*L)))≤(D/R)*u^(-η) := by
    have HpLog : Real.log (p:ℝ)≤u := by
      simpa only [Real.log_exp] using Real.log_le_log (by exact_mod_cast hp.pos) hpB
    calc
      _ ≤ L*(D*u/(z*(R*L))) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HpLog hD) (by positivity)) hL.le
      _ = (D/R)*(u/z) := by field_simp [hR₀.ne',hL.ne',hZ₀.ne'] <;> ring
      _ = _ := by
        unfold z R
        rw [show u/u^(1+η)=u^(-η) from by
          calc
            _ = u^(1:ℝ)/u^(1+η) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_sub hu₀]; congr 1 <;> ring]
  have hRecip : 1-η≤1/R := (le_div_iff₀ hR₀).mpr (by unfold R; nlinarith [sq_nonneg η])
  change 1-ε≤L*_
  change L*(1/(R*L)-K*(R*L)^(-(5/4):ℝ)-D*Real.log (p:ℝ)/(z*(R*L)))≤_ at HP
  rw [mul_sub,mul_sub,hLead] at HP
  change K*L^(-(1/4):ℝ)<ε/4 at h₁
  change (D/R)*u^(-η)<ε/4 at h₂
  unfold η at hRecip
  linarith

#print axioms pratt_labels_actual_deficit_liminf
end
end Pratt
