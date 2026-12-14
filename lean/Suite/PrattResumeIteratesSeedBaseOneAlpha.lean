import Suite.PrattResumeIteratesSeedBaseOne
import Suite.PrattResumeIteratesDyadicBV

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Actual uniform original base range at one link. The premise on N is
t=2N≥2Y₀ and dJ≤L^δ, with L=e^T. Small-modulus BV alone
supplies this branch and the genuine ordinal residue loss is included. -/
theorem pratt_seed_base_one_source_uniform_scale (η δ α : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (hα : 0<α) (hBV : PrattIteratesDyadicBV) :
    ∃ c : ℝ,0<c ∧ ∃ N₀ : ℕ,∀ N≥N₀,∀ X : ℕ,2*N≤X→∀ T : ℝ,0≤T→
      α*Real.exp (η*T)≤Real.log (N:ℝ)→∀ e : PrattIteratesSeedChoice,
      2≤e.modulus→0<e.stripes→e.stripe<e.stripes→
      ((e.modulus*e.stripes:ℕ):ℝ)≤Real.exp (δ*T)→
      c*Real.exp (-δ*T)*(N:ℝ)/Real.log (N:ℝ)≤
        (((prattSeedPrimeDyad N).filter (fun p=>PrattIteratesSeedAt X e 1 p)).card:ℝ) := by
  let H₀ := δ/η
  let H := H₀+1
  let c := Real.log 4/48
  have hH₀ : 0≤H₀ := by dsimp [H₀]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨C,hC,hErr⟩ := hBV (H+3) (by linarith)
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hE : ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^H≤(N:ℝ)^(1/4:ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop H (by norm_num : (0:ℝ)<1/4)).comp_tendsto hNat).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with N h₂ hN
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    simpa only [Function.comp_apply,Real.norm_of_nonneg
      (Real.rpow_nonneg (Real.log_nonneg hN1) _),Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
      one_mul] using h₂
  have hC₀ : ∀ᶠ N : ℕ in atTop, C≤c*(Real.log (N:ℝ))^2 := by
    have h := ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp hL).const_mul_atTop hc
    exact h.eventually_ge_atTop C
  have hUnit : ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^(H+1)≤c*(N:ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (H+1) (show (0:ℝ)<1 by norm_num)).comp_tendsto hNat).bound hc
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with N h₂ hN
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    simpa only [Function.comp_apply,Real.rpow_one,Real.norm_of_nonneg
      (Real.rpow_nonneg (Real.log_nonneg hN1) _),Real.norm_of_nonneg hN0.le] using h₂
  have hA := hL.eventually_ge_atTop (max 1 ((α^H₀)⁻¹))
  have hAll := hErr.and (hE.and (hC₀.and (hUnit.and
    (pratt_prime_dyad_count_elementary.and ((eventually_ge_atTop (2:ℕ)).and hA)))))
  obtain ⟨N₀,hAll₀⟩ := eventually_atTop.mp hAll
  refine ⟨c,hc,N₀,?_⟩
  intro N hN X hX T hT hNY e hd hJ hr hDJ
  obtain ⟨hB,hExpo,hCBrad,hU,hπ,hN2,hAl⟩ := hAll₀ N hN
  let l := Real.log (N:ℝ)
  let E := Real.exp (δ*T)
  let D := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN2R : (2:ℝ)≤N := by exact_mod_cast hN2
  change max 1 ((α^H₀)⁻¹)≤l at hAl
  have hl1 : 1≤l := (le_max_left _ _).trans hAl
  have hl : 0<l := by linarith
  have hE0 : 0<E := Real.exp_pos _
  have hEl : E≤l^H := by
    have F := Real.rpow_le_rpow (mul_pos hα (Real.exp_pos _)).le hNY hH₀
    rw [Real.mul_rpow hα.le (Real.exp_nonneg _),←Real.exp_mul] at F
    have hEq : η*T*H₀=δ*T := by dsimp [H₀]; field_simp [hη.ne']; ring
    rw [hEq] at F
    have hαH := Real.rpow_pos_of_pos hα H₀
    have Hq : E≤l^H₀/(α^H₀) :=
      (le_div_iff₀ hαH).mpr ((mul_comm E _).trans_le F)
    refine Hq.trans ?_
    rw [div_eq_mul_inv,show H=H₀+1 by rfl,Real.rpow_add hl,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hAl) (Real.rpow_nonneg hl.le _)
  have hdD : e.modulus≤D := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hdJ : (e.modulus:ℝ)≤((e.modulus*e.stripes:ℕ):ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right e.modulus hJ
    exact hdJ.trans (hDJ.trans (hEl.trans hExpo))
  have hπ' : 4*c*(N:ℝ)/l≤((prattSeedPrimeDyad N).card:ℝ) := by
    rw [pratt_seed_prime_dyad_eq_sparse]
    apply le_trans _ hπ
    have hL' : 0<Real.log (2*(N:ℝ)) := by apply Real.log_pos; linarith
    have hLL : Real.log (2*(N:ℝ))≤2*l := by
      rw [Real.log_mul (by norm_num) hN0.ne']
      dsimp [l]
      linarith only [Real.log_le_log (show (0:ℝ)<2 by norm_num) hN2R]
    apply (div_le_div_iff₀ hl hL').mpr
    have h := mul_le_mul_of_nonneg_left hLL (show 0≤4*c*(N:ℝ) by positivity)
    dsimp [c] at h ⊢
    linarith only [h]
  have hBudget : prattSeedBVBudget N D≤c*(N:ℝ)/(E*l) := by
    apply hB.trans
    have hLpow : l^(H+3)=l^(H+1)*l^2 := by
      rw [show H+3=(H+1)+(2:ℝ) by ring,Real.rpow_add hl,Real.rpow_two]
    change C*(N:ℝ)/l^(H+3)≤_
    rw [hLpow]
    have hlPow : 0<l^(H+1) := Real.rpow_pos_of_pos hl _
    have HE : E*l≤l^(H+1) := by
      rw [Real.rpow_add hl,Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hEl hl.le
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<E*l) HE)
    apply (div_le_div_iff₀ (by positivity : 0<l^(H+1)*l^2) hlPow).mpr
    have H := mul_le_mul_of_nonneg_right hCBrad (show 0≤(N:ℝ)*l^(H+1) by positivity)
    nlinarith only [H]
  have hOne : (1:ℝ)≤c*(N:ℝ)/(E*l) := by
    apply (le_div_iff₀ (by positivity : 0<E*l)).mpr
    have HE : E*l≤l^(H+1) := by
      rw [Real.rpow_add hl,Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hEl hl.le
    simpa only [one_mul] using HE.trans hU
  have hBase := pratt_seed_base_one_from_BV X N D e hX hd hdD hJ hr
  have hJ1 : (1:ℝ)≤e.stripes := by exact_mod_cast hJ
  have hdJ : 0<(e.modulus:ℝ)*(e.stripes:ℝ) := by positivity
  have h1 := div_le_div_of_nonneg_left (show 0≤4*c*(N:ℝ)/l by positivity) hdJ
    (by exact_mod_cast hDJ : (e.modulus:ℝ)*(e.stripes:ℝ)≤E)
  have h2 := div_le_div_of_nonneg_right hπ' hdJ.le
  have h3 := div_le_div_of_nonneg_left (show 0≤prattSeedBVBudget N D from Finset.sum_nonneg
    (fun _ _=>abs_nonneg _)) (by norm_num : (0:ℝ)<1) hJ1
  rw [div_one] at h3
  have h12 := h1.trans h2
  rw [div_div] at h12
  have hEq : c*Real.exp (-δ*T)*(N:ℝ)/l=c*(N:ℝ)/(l*E) := by
    rw [neg_mul,Real.exp_neg]
    dsimp only [E]
    field_simp [hl.ne',(Real.exp_pos (δ*T)).ne']
    ring
  rw [hEq]
  rw [mul_comm E l] at hBudget hOne
  have h4 : 4*c*(N:ℝ)/(l*E)=4*(c*(N:ℝ)/(l*E)) := by ring
  rw [h4] at h12
  linarith only [h12,h3,hBase,hBudget,hOne]

#print axioms pratt_seed_base_one_source_uniform_scale
end
end Pratt
