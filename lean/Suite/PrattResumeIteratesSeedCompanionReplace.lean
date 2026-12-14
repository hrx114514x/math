import Suite.PrattResumeIteratesSeedCompanionKernel
import Suite.PrattResumeIteratesSeedWeightedPError

namespace Pratt
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual companion G_j(t)/t test in literal P; the true finite
weighted row has an explicit O(V^(-1/20)/p) Abel-model replacement
once the lower endpoint is inside the P range. -/
theorem pratt_seed_companion_P_weighted_replacement (hP : PrattProgressionP)
    (η R D : ℝ) (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) :
    ∃ C : ℝ,0≤C ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤C*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ p, p.Prime → Q<p → p≤2*Q → p∉E →
          ∀ (j a n : ℕ) (Z : ℝ), 1≤j → 1<a → 1≤Real.log (a:ℝ) →
          (p:ℝ)^(1+η)≤a → ((a+n:ℕ):ℝ)≤(p:ℝ)^R → ((a+n:ℕ):ℝ)≤Z →
            let w (t : ℕ) := prattSeedCompanionG j Z (t:ℝ)/(t:ℝ)
            |prattEarlyProgressionWeighted p a n w-prattEarlyAbelModel (prattEarlyCountModel p) w a n|≤
              (C*(Real.log (p:ℝ))^(-(1/20:ℝ)))*prattSeedCompanionG j Z (a:ℝ)*(R+2)/(p:ℝ) := by
  obtain ⟨C,hC,Q₀,hQ₀⟩ := hP η R D hη hη1 hR hD
  refine ⟨C,hC,Q₀,?_⟩
  intro Q hQ
  obtain ⟨E,hE,hEC,hGood⟩ := hQ₀ Q hQ
  refine ⟨E,hE,hEC,?_⟩
  intro p hp hQp hpQ hpE j a n Z hj ha hLa hLo hUp hZ
  dsimp only
  let δ := C*(Real.log (p:ℝ))^(-(1/20:ℝ))
  let G := prattSeedCompanionG j Z
  let w (t : ℕ) := G (t:ℝ)/(t:ℝ)
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
  have hpl : 0<Real.log (p:ℝ) := Real.log_pos hp1
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have ha1 : (1:ℝ)<a := by exact_mod_cast ha
  have ha0 : (0:ℝ)<a := zero_lt_one.trans ha1
  have hz1 : 1<Z := ha1.trans_le ((by exact_mod_cast Nat.le_add_right a n : (a:ℝ)≤((a+n:ℕ):ℝ)).trans hZ)
  have hzL : 0<Real.log Z := Real.log_pos hz1
  have hGP (x : ℝ) (hx : (a:ℝ)≤x) (hZx : x≤Z) : 0≤G x := by
    have hxl : 0<Real.log x := Real.log_pos (ha1.trans_le hx)
    have hL : Real.log x≤Real.log Z := Real.log_le_log (ha0.trans_le hx) hZx
    have hLog := Real.log_nonneg ((le_div_iff₀ hxl).mpr (by simpa only [one_mul] using hL))
    dsimp [G,prattSeedCompanionG]
    positivity
  have hGM (x y : ℝ) (hx : (a:ℝ)≤x) (hy : y≤Z) (hxy : x≤y) : G y≤G x := by
    have hx0 := ha0.trans_le hx
    have hlx := Real.log_pos (ha1.trans_le hx)
    have hly := Real.log_pos (ha1.trans_le (hx.trans hxy))
    have hlyZ := Real.log_le_log (hx0.trans_le hxy) hy
    have hL := div_le_div_of_nonneg_left hzL.le hlx (Real.log_le_log hx0 hxy)
    have H := Real.log_le_log (div_pos hzL hly) hL
    have hLog := Real.log_nonneg ((le_div_iff₀ hly).mpr (by simpa only [one_mul] using hlyZ))
    dsimp [G,prattSeedCompanionG]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hLog H _) (by positivity)
  have hpa : (p:ℝ)≤a := by
    refine (show (p:ℝ)≤(p:ℝ)^(1+η) from ?_).trans hLo
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith : (1:ℝ)≤1+η)
  have hR' : Real.log ((a+n:ℕ):ℝ)≤R*Real.log (a:ℝ) := by
    have hX : (0:ℝ)<((a+n:ℕ):ℝ) := ha0.trans_le (by exact_mod_cast Nat.le_add_right a n)
    have hU := Real.log_le_log hX hUp
    rw [Real.log_rpow hp0] at hU
    exact hU.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpa) (by linarith))
  apply pratt_seed_weighted_P_abel_error p a n w δ (G (a:ℝ)) R hp.pos ha hδ
      (hGP _ le_rfl ((by exact_mod_cast Nat.le_add_right a n : (a:ℝ)≤((a+n:ℕ):ℝ)).trans hZ)) hR' hLa
  · intro i hi
    have hx : (a:ℝ)≤((a+i:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a i
    have hy : ((a+i:ℕ):ℝ)≤Z := (by exact_mod_cast Nat.add_le_add_left hi a : ((a+i:ℕ):ℝ)≤((a+n:ℕ):ℝ)).trans hZ
    exact ⟨div_nonneg (hGP _ hx hy) (ha0.trans_le hx).le,
      div_le_div_of_nonneg_right (hGM _ _ le_rfl hy hx) (ha0.trans_le hx).le⟩
  · intro i hi
    have hx : (a:ℝ)≤((a+i:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a i
    have hxy : ((a+i:ℕ):ℝ)≤((a+i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ (a+i)
    have hy : ((a+i+1:ℕ):ℝ)≤Z := (by exact_mod_cast (show a+i+1≤a+n by omega) : ((a+i+1:ℕ):ℝ)≤((a+n:ℕ):ℝ)).trans hZ
    exact (div_le_div_of_nonneg_left (hGP _ (hx.trans hxy) hy) (ha0.trans_le hx) hxy).trans
      (div_le_div_of_nonneg_right (hGM _ _ hx hy hxy) (ha0.trans_le hx).le)
  · intro i hi
    have hLow : (p:ℝ)^(1+η)≤((a+i:ℕ):ℝ) := hLo.trans (by exact_mod_cast Nat.le_add_right a i)
    have hHigh : ((a+i:ℕ):ℝ)≤(p:ℝ)^R :=
      (by exact_mod_cast Nat.add_le_add_left hi a : ((a+i:ℕ):ℝ)≤((a+n:ℕ):ℝ)).trans hUp
    exact hGood p hp hQp hpQ hpE (a+i) hLow hHigh

#print axioms pratt_seed_companion_P_weighted_replacement
end
end Pratt

