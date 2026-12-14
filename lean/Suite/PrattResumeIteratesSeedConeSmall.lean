import Suite.PrattResumeIteratesSeedSpreadMesh
import Suite.PrattResumeIteratesSeedConeStep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem pratt_seed_cone_cap_lower (V η δ γ T : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (hγ : 0≤γ) (hT : 0≤T)
    (hV : Real.exp (η*T)≤V) :
    V^(-δ/η)≤prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) (Real.exp V) := by
  have hV1 := (Real.one_le_exp (mul_nonneg hη.le hT)).trans hV
  have hV0 := zero_lt_one.trans_le hV1
  have hE : Real.exp (η*T)^(-δ/η) = Real.exp (-δ*T) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    field_simp [hη.ne']
    ring
  have hVP := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hV
    (show -δ/η≤0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  rw [hE] at hVP
  unfold prattSeedConeCap prattSeedConeClock
  rw [Real.log_exp]
  have hτ : 0≤Real.log (V/Real.exp (η*T)) :=
    Real.log_nonneg ((le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul] using hV))
  apply le_min
  · exact Real.rpow_le_one_of_one_le_of_nonpos hV1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  · exact hVP.trans (le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp (mul_nonneg hγ hτ)))

/-- Small rounded log-mesh and each individual prime weight fit
the same cap budget, uniformly over all legal T. -/
theorem pratt_seed_small_mesh_and_entries (k : ℕ) (θ b a γ η δ c : ℝ)
    (hθ : 0<θ) (hb : 0<b) (hba : b<a) (ha : a<θ^k) (hγ : 0≤γ)
    (hη : 0<η) (hδ : 0≤δ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,
      let V := Real.log (N:ℝ)
      let h := Real.log 2/V
      h≤a-b ∧ h*(b^(γ-1)*prattSeedSpreadG k θ b)≤1 ∧
      ∀ T : ℝ,0≤T → Real.exp (η*T)≤V → ∀ q : ℕ,
        (N:ℝ)^b≤(q:ℝ) → (q:ℝ)≤(N:ℝ)^a →
        prattSeedSpreadG k θ (Real.log (q:ℝ)/V)/(q:ℝ)≤
          c*prattSeedConeCap (Real.exp (-δ*T)) γ (Real.exp (η*T)) (N:ℝ) := by
  let G := prattSeedSpreadG k θ b
  let D := δ/η
  have hG : 0≤G := pratt_seed_spread_G_nonnegative hb ha.le _ ⟨le_rfl,hba.le⟩
  have hd : 0≤D := by dsimp [D]; positivity
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hS : 0<c/(G+1) := by positivity
  have hO := ((isLittleO_log_rpow_rpow_atTop D hb).comp_tendsto hNat).bound hS
  filter_upwards [hO,hLog.eventually_ge_atTop (Real.log 2/(a-b)),
    hLog.eventually_ge_atTop (Real.log 2*(b^(γ-1)*G)),eventually_ge_atTop (2:ℕ)]
    with N hO hS₁ hS₂ hN
  dsimp only
  let V := Real.log (N:ℝ)
  let h := Real.log 2/V
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hV := Real.log_pos hN1
  change Real.log 2/(a-b)≤V at hS₁
  change Real.log 2*(b^(γ-1)*G)≤V at hS₂
  have hOne : h≤a-b := (div_le_iff₀ hV).mpr
    (((div_le_iff₀ (sub_pos.mpr hba)).mp hS₁).trans_eq (by ring))
  have hTwo : h*(b^(γ-1)*G)≤1 := by
    rw [show h*(b^(γ-1)*G)=Real.log 2*(b^(γ-1)*G)/V by dsimp only [h]; ring]
    exact (div_le_iff₀ hV).mpr (by rw [one_mul]; exact hS₂)
  refine ⟨hOne,hTwo,?_⟩
  intro T hT hTV q hqB hqA
  have hO' : V^D≤(c/(G+1))*(N:ℝ)^b := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.rpow_nonneg hV.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] using hO
  have hq0 : 0<(q:ℝ) := (Real.rpow_pos_of_pos hN0 b).trans_le hqB
  have hLogB := Real.log_le_log (Real.rpow_pos_of_pos hN0 b) hqB
  have hLogA := Real.log_le_log hq0 hqA
  rw [Real.log_rpow hN0] at hLogB hLogA
  have hQ : Real.log (q:ℝ)/V∈Icc b a :=
    ⟨(le_div_iff₀ hV).mpr hLogB,(div_le_iff₀ hV).mpr hLogA⟩
  have hGq : prattSeedSpreadG k θ (Real.log (q:ℝ)/V)≤G :=
    pratt_seed_spread_G_antitone hθ hb ha.le ⟨le_rfl,hba.le⟩ hQ hQ.1
  have hBound : G/(q:ℝ)≤c*V^(-δ/η) := by
    rw [show -δ/η= -D by dsimp [D]; ring,Real.rpow_neg hV.le]
    apply (div_le_iff₀ hq0).mpr
    rw [show c*(V^D)⁻¹*(q:ℝ)=c*(q:ℝ)/(V^D) by ring]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hV D)).mpr
    have hO'' := hO'.trans (mul_le_mul_of_nonneg_left hqB (by positivity : 0≤c/(G+1)))
    calc
      _ ≤ (G+1)*V^D := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hV.le _)
      _ ≤ (G+1)*(c/(G+1)*(q:ℝ)) := mul_le_mul_of_nonneg_left hO'' (by positivity)
      _ = _ := by field_simp [(show (G+1)≠0 by positivity)]
  have hCap := pratt_seed_cone_cap_lower V η δ γ T hη hδ hγ hT hTV
  rw [Real.exp_log hN0] at hCap
  exact (div_le_div_of_nonneg_right hGq hq0.le).trans
    (hBound.trans (mul_le_mul_of_nonneg_left hCap hc.le))

#print axioms pratt_seed_cone_cap_lower
#print axioms pratt_seed_small_mesh_and_entries
end
end Pratt
