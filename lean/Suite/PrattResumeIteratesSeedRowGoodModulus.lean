import Suite.PrattResumeIteratesSeedCompanionFullRow
namespace Pratt
open Set MeasureTheory Classical
open scoped Interval
noncomputable section
set_option maxHeartbeats 7000000

theorem pratt_seed_companion_weighted_replacement_from_good_modulus
    (p j a n : ℕ) (Z η R C : ℝ) (hp : p.Prime) (hη : 0<η) (hR : 1+η<R)
    (hC : 0≤C) (hj : 1≤j) (ha : 1<a) (hLa : 1≤Real.log (a:ℝ))
    (hLo : (p:ℝ)^(1+η)≤a) (hUp : ((a+n:ℕ):ℝ)≤(p:ℝ)^R) (hZ : ((a+n:ℕ):ℝ)≤Z)
    (hGood : ∀ y : ℕ,(p:ℝ)^(1+η)≤y → (y:ℝ)≤(p:ℝ)^R →
        |(prattProgressionPrimeCount y p:ℝ)-(y:ℝ)/((p:ℝ)*Real.log (y:ℝ))| ≤
          C*(Real.log (p:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((p:ℝ)*Real.log (y:ℝ)))) :
    let w (t : ℕ) := prattSeedCompanionG j Z (t:ℝ)/(t:ℝ)
    |prattEarlyProgressionWeighted p a n w-prattEarlyAbelModel (prattEarlyCountModel p) w a n|≤
      (C*(Real.log (p:ℝ))^(-(1/20:ℝ)))*prattSeedCompanionG j Z (a:ℝ)*(R+2)/(p:ℝ) := by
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
    exact hGood (a+i) hLow hHigh

private theorem seed_companion_weight_properties (j : ℕ) (a b Z : ℝ)
    (ha : 1<a) (hab : a≤b) (hbZ : b≤Z) :
    let w := fun t : ℝ=>prattSeedCompanionG j Z t/t
    ContinuousOn w (Icc a b) ∧ AntitoneOn w (Icc a b) ∧ ∀ x∈Icc a b,0≤w x := by
  dsimp only
  have hp (t : ℝ) (ht : t∈Icc a b) : 0<t ∧ 0<Real.log t := by
    have h := ha.trans_le ht.1
    exact ⟨zero_lt_one.trans h,Real.log_pos h⟩
  have hzL : 0<Real.log Z := Real.log_pos (ha.trans_le (hab.trans hbZ))
  have hG (t : ℝ) (ht : t∈Icc a b) : 0≤prattSeedCompanionG j Z t := by
    have hLog := Real.log_nonneg ((le_div_iff₀ (hp t ht).2).mpr (by
      simpa only [one_mul] using Real.log_le_log (hp t ht).1 (ht.2.trans hbZ)))
    unfold prattSeedCompanionG
    positivity
  have hlc : ContinuousOn (fun t : ℝ=>Real.log t) (Icc a b) :=
    continuousOn_id.log (fun t ht=>(hp t ht).1.ne')
  have hgc : ContinuousOn (fun t : ℝ=>Real.log (Real.log Z/Real.log t)) (Icc a b) :=
    (continuousOn_const.div hlc (fun t ht=>(hp t ht).2.ne')).log
      (fun t ht=>div_ne_zero hzL.ne' (hp t ht).2.ne')
  refine ⟨((hgc.pow _).div_const _).div continuousOn_id (fun t ht=>(hp t ht).1.ne'),?_,
    fun t ht=>div_nonneg (hG t ht) (hp t ht).1.le⟩
  intro x hx y hy hxy
  have hL : Real.log x≤Real.log y := Real.log_le_log (hp x hx).1 hxy
  have H := Real.log_le_log (div_pos hzL (hp y hy).2)
    (div_le_div_of_nonneg_left hzL.le (hp x hx).2 hL)
  have hLog := Real.log_nonneg ((le_div_iff₀ (hp y hy).2).mpr (by
      simpa only [one_mul] using Real.log_le_log (hp y hy).1 (hy.2.trans hbZ)))
  have hGxy : prattSeedCompanionG j Z y≤prattSeedCompanionG j Z x :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hLog H _) (by positivity)
  exact (div_le_div_of_nonneg_left (hG y hy) (hp x hx).1 hxy).trans
    (div_le_div_of_nonneg_right hGxy (hp x hx).1.le)

private theorem seed_companion_kernel_subinterval (j : ℕ) (A B Z : ℝ)
    (hj : 1≤j) (hA : 1<A) (hAB : A≤B) (hBZ : B≤Z) :
    (∫ t in A..B,prattSeedCompanionG j Z t/(t*Real.log t)) =
      prattSeedCompanionG (j+1) Z A-prattSeedCompanionG (j+1) Z B := by
  let f := fun t : ℝ=>prattSeedCompanionG j Z t/(t*Real.log t)
  have H (a b : ℝ) (ha : A≤a) (hb : b≤Z) (hab : a≤b) :
      IntervalIntegrable f volume a b := by
    have hMem (t : ℝ) (ht : t∈[[a,b]]) : 1<t := hA.trans_le (ha.trans ((uIcc_of_le hab ▸ ht).1))
    have hW := (seed_companion_weight_properties j a b Z (hA.trans_le ha) hab hb).1
    have hW' : ContinuousOn (fun t : ℝ=>prattSeedCompanionG j Z t/t) [[a,b]] :=
      uIcc_of_le hab ▸ hW
    have hLog : ContinuousOn (fun t : ℝ=>Real.log t) [[a,b]] :=
      continuousOn_id.log (fun t ht=>(zero_lt_one.trans (hMem t ht)).ne')
    have hInt : IntervalIntegrable (fun t : ℝ=>(prattSeedCompanionG j Z t/t)/Real.log t) volume a b :=
      (hW'.div hLog (fun t ht=>(Real.log_pos (hMem t ht)).ne')).intervalIntegrable
    convert hInt using 1
    ext t
    rw [div_div]
  have hJoined := intervalIntegral.integral_add_adjacent_intervals
    (H A B le_rfl hBZ hAB) (H B Z hAB le_rfl hBZ)
  change (∫ t in A..B,f t)+(∫ t in B..Z,f t)=∫ t in A..Z,f t at hJoined
  dsimp only [f] at hJoined
  rw [pratt_seed_companion_kernel_integral j B Z hj (hA.trans_le hAB) hBZ,
    pratt_seed_companion_kernel_integral j A Z hj hA (hAB.trans hBZ)] at hJoined
  linarith only [hJoined]

theorem pratt_seed_companion_weighted_full_from_good_modulus
    (p j a n : ℕ) (Z η R C : ℝ) (hp : p.Prime) (hη : 0<η) (hR : 1+η<R)
    (hC : 0≤C) (hj : 1≤j) (ha : 1<a) (hLa : 1≤Real.log (a:ℝ))
    (hLo : (p:ℝ)^(1+η)≤a) (hUp : ((a+n:ℕ):ℝ)≤(p:ℝ)^R) (hZ : ((a+n:ℕ):ℝ)≤Z)
    (hGood : ∀ y : ℕ,(p:ℝ)^(1+η)≤y → (y:ℝ)≤(p:ℝ)^R →
        |(prattProgressionPrimeCount y p:ℝ)-(y:ℝ)/((p:ℝ)*Real.log (y:ℝ))| ≤
          C*(Real.log (p:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((p:ℝ)*Real.log (y:ℝ)))) :
    let w (t : ℝ) := prattSeedCompanionG j Z t/t
    let J := (prattSeedCompanionG (j+1) Z (a:ℝ)-
        prattSeedCompanionG (j+1) Z ((a+n:ℕ):ℝ))/(p:ℝ)
    |prattEarlyProgressionWeighted p a n (fun t=>w (t:ℝ))-J|≤
      (C*(Real.log (p:ℝ))^(-(1/20:ℝ)))*prattSeedCompanionG j Z (a:ℝ)*(R+2)/(p:ℝ)+
        (w (a:ℝ)-w ((a+n:ℕ):ℝ))/((p:ℝ)*Real.log (a:ℝ))+J/Real.log (a:ℝ) := by
  dsimp only
  let w (t : ℝ) := prattSeedCompanionG j Z t/t
  let J := (prattSeedCompanionG (j+1) Z (a:ℝ)-
      prattSeedCompanionG (j+1) Z ((a+n:ℕ):ℝ))/(p:ℝ)
  let M := prattEarlyAbelModel (prattEarlyCountModel p) (fun t=>w (t:ℝ)) a n
  let W := ∫ x : ℝ in (a:ℝ)..((a+n:ℕ):ℝ),w x/((p:ℝ)*Real.log x)
  let S := prattEarlyProgressionWeighted p a n (fun t=>w (t:ℝ))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have ha1 : (1:ℝ)<a := by exact_mod_cast ha
  have hAN : (a:ℝ)≤((a+n:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a n
  obtain ⟨hWc,hWa,hWn⟩ := seed_companion_weight_properties j (a:ℝ) ((a+n:ℕ):ℝ) Z ha1 hAN hZ
  have H := pratt_seed_AP_model_kernel_approx p a n w hp.pos hLa ha hWc hWa hWn
  change 0≤W-M ∧ W-M≤(w (a:ℝ)-w ((a+n:ℕ):ℝ))/((p:ℝ)*Real.log (a:ℝ))+W/Real.log (a:ℝ) at H
  have hWJ : W=J := by
    dsimp [W,J,w]
    rw [←seed_companion_kernel_subinterval j (a:ℝ) ((a+n:ℕ):ℝ) Z hj ha1 hAN hZ,
      ←intervalIntegral.integral_div]
    congr 1
    ext x
    rw [div_div,div_div]
    ring
  rw [hWJ] at H
  have HB := pratt_seed_companion_weighted_replacement_from_good_modulus p j a n Z η R C hp hη hR hC hj ha hLa hLo hUp hZ hGood
  change |S-M|≤_ at HB
  change |S-J|≤_
  have H₀ : |M-J|=J-M := by rw [←neg_sub,abs_neg,abs_of_nonneg H.1]
  have H₁ : S-J=(S-M)+(M-J) := by ring
  rw [H₁]
  apply (abs_add_le _ _).trans
  rw [H₀]
  exact (add_le_add HB H.2).trans_eq (by ring)


#print axioms pratt_seed_companion_weighted_full_from_good_modulus
end
end Pratt

