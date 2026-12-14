import Suite.PrattResumeIteratesSeedCellIntegral
import Suite.PrattResumeIteratesSeedIntegerCell

namespace Pratt
open Set MeasureTheory Classical
open scoped Interval
noncomputable section
set_option maxHeartbeats 6000000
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


/-- The literal real-cutoff, fixed-depth companion good row.
The four error terms are the P, Abel mesh, density derivative and
two rounded-endpoint errors. It holds also if the cell has size zero. -/
theorem pratt_seed_companion_good_row_exact_cut
    (P q j : ℕ) (θ η R C : ℝ) (hq : q.Prime) (hP : 1<P) (hθ : 0<θ)
    (hθ1 : θ≤1) (hη : 0<η) (hR : 1+η<R) (hC : 0≤C) (hj : 1≤j)
    (hRange : (q:ℝ)≤(P:ℝ)^(θ^(j+1)))
    (hGood : ∀ y : ℕ,(q:ℝ)^(1+η)≤y → (y:ℝ)≤(q:ℝ)^R →
        |(prattProgressionPrimeCount y q:ℝ)-(y:ℝ)/((q:ℝ)*Real.log (y:ℝ))| ≤
          C*(Real.log (q:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((q:ℝ)*Real.log (y:ℝ)))) :
    let Z := (P:ℝ)^(θ^j)
    let L := (q:ℝ)^(1/θ)
    let a := ⌈L⌉₊-1
    let B := ⌊Z⌋₊
    let w (t : ℝ) := prattSeedCompanionG j Z t/t
    let J := (prattSeedCompanionG (j+1) Z (a:ℝ)-prattSeedCompanionG (j+1) Z (B:ℝ))/(q:ℝ)
    (q:ℝ)^(1+η)≤a → (B:ℝ)≤(q:ℝ)^R → 1≤Real.log (a:ℝ) →
    |prattFixedSpreadLift P θ (fun p=>if (p:ℝ)≤Z then w (p:ℝ) else 0) q-
      prattSeedCompanionG (j+1) ((P:ℝ)^(θ^(j+1))) (q:ℝ)/(q:ℝ)|≤
        (C*(Real.log (q:ℝ))^(-(1/20:ℝ)))*prattSeedCompanionG j Z (a:ℝ)*(R+2)/(q:ℝ)+
          (w (a:ℝ)-w (B:ℝ))/((q:ℝ)*Real.log (a:ℝ))+J/Real.log (a:ℝ)+
          2*(w (a:ℝ)/Real.log (a:ℝ))/(q:ℝ) := by
  dsimp only
  intro haP hBP hla
  let Z := (P:ℝ)^(θ^j)
  let L := (q:ℝ)^(1/θ)
  let a := ⌈L⌉₊-1
  let B := ⌊Z⌋₊
  let w (t : ℝ) := prattSeedCompanionG j Z t/t
  let f (t : ℝ) := w t/Real.log t
  let J := (prattSeedCompanionG (j+1) Z (a:ℝ)-prattSeedCompanionG (j+1) Z (B:ℝ))/(q:ℝ)
  have hP1 : (1:ℝ)<P := by exact_mod_cast hP
  have hP0 := zero_lt_one.trans hP1
  have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hL : 1<L := Real.one_lt_rpow hq1 (by positivity)
  have hLZ : L≤Z := by
    have H := Real.rpow_le_rpow hq0.le hRange (show 0≤1/θ by positivity)
    have hpow : θ^(j+1)*(1/θ)=θ^j := by rw [pow_succ]; field_simp [hθ.ne']
    rwa [←Real.rpow_mul hP0.le,hpow] at H
  have hZP : Z≤2*(P:ℝ) := by
    calc
      Z ≤ (P:ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1.le
          (pow_le_one₀ hθ.le hθ1 : θ^j≤1)
      _ ≤ _ := by linarith
  have hqA : (q:ℝ)≤a := (show (q:ℝ)≤(q:ℝ)^(1+η) by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hq1.le (show (1:ℝ)≤1+η by linarith)).trans haP
  have ha1R : (1:ℝ)<a := hq1.trans_le hqA
  have ha1 : 1<a := by exact_mod_cast ha1R
  obtain ⟨haL,hLa,hBZ,hZB,haB,hCut⟩ := pratt_seed_integer_cell_cuts L Z hL hLZ
  have hB : a+(B-a)=B := by omega
  have hW : prattFixedSpreadLift P θ (fun p=>if (p:ℝ)≤Z then w (p:ℝ) else 0) q =
      prattEarlyProgressionWeighted q a (B-a) (fun t=>w (t:ℝ)) :=
    pratt_seed_actual_lift_integer_cell P q θ Z (fun p=>w (p:ℝ)) hq hθ hL hZP hLZ
  have hProw := pratt_seed_companion_weighted_full_from_good_modulus q j a (B-a) Z η R C hq hη hR hC
    hj ha1 hla haP (by rw [hB]; exact hBP) (by rw [hB]; exact hBZ) hGood
  dsimp only at hProw
  rw [hB] at hProw
  have habZ : (a:ℝ)≤Z := haL.le.trans hLZ
  have hWProp := seed_companion_weight_properties j (a:ℝ) Z Z ha1R habZ le_rfl
  have hLog t (ht : t∈Icc (a:ℝ) Z) : 0<Real.log t :=
    Real.log_pos (ha1R.trans_le ht.1)
  have hFc : ContinuousOn f (Icc (a:ℝ) Z) := hWProp.1.div
    (continuousOn_id.log (fun t ht=>(zero_lt_one.trans (ha1R.trans_le ht.1)).ne'))
    (fun t ht=>(hLog t ht).ne')
  have hF t (ht : t∈Icc (a:ℝ) Z) : 0≤f t ∧ f t≤w (a:ℝ)/Real.log (a:ℝ) := by
    have haI : (a:ℝ)∈Icc (a:ℝ) Z := ⟨le_rfl,habZ⟩
    have hp := hLog a haI
    have hM := Real.log_le_log (zero_lt_one.trans ha1R) ht.1
    exact ⟨div_nonneg (hWProp.2.2 t ht) (hLog t ht).le,
      (div_le_div_of_nonneg_left (hWProp.2.2 t ht) hp hM).trans
      (div_le_div_of_nonneg_right (hWProp.2.1 haI ht ht.1) hp.le)⟩
  have hCell := pratt_seed_cell_integral_error f (a:ℝ) (B:ℝ) L Z (w (a:ℝ)/Real.log (a:ℝ))
    (by exact_mod_cast haB) haL.le hBZ hLZ (by linarith only [hLa])
    (by linarith only [hZB]) (hF a ⟨le_rfl,habZ⟩).1 hFc hF
  have hIB : (∫ t in (a:ℝ)..(B:ℝ),f t)=J*(q:ℝ) := by
    have H := seed_companion_kernel_subinterval j (a:ℝ) (B:ℝ) Z hj ha1R (by exact_mod_cast haB) hBZ
    have hFE : f=(fun t : ℝ=>prattSeedCompanionG j Z t/(t*Real.log t)) := by
      funext t
      dsimp [f,w]
      rw [div_div]
    rw [hFE,H]
    dsimp [J]
    field_simp [hq0.ne']
  have hIL : (∫ t in L..Z,f t)=prattSeedCompanionG (j+1) ((P:ℝ)^(θ^(j+1))) (q:ℝ) := by
    dsimp only [f,w,L,Z]
    simp_rw [div_div]
    exact pratt_seed_companion_kernel_exact_row j (P:ℝ) (q:ℝ) θ hj hP1 hq1 hθ hRange
  rw [hIB,hIL] at hCell
  let G := prattSeedCompanionG (j+1) ((P:ℝ)^(θ^(j+1))) (q:ℝ)
  have hE : |J-G/(q:ℝ)|≤2*(w (a:ℝ)/Real.log (a:ℝ))/(q:ℝ) := by
    rw [show J-G/(q:ℝ)=(J*(q:ℝ)-G)/(q:ℝ) by field_simp [hq0.ne'],abs_div,abs_of_pos hq0]
    exact div_le_div_of_nonneg_right hCell hq0.le
  rw [hW]
  change |prattEarlyProgressionWeighted q a (B-a) (fun t=>w (t:ℝ))-G/(q:ℝ)|≤_
  rw [show prattEarlyProgressionWeighted q a (B-a) (fun t=>w (t:ℝ))-G/(q:ℝ)=
    (prattEarlyProgressionWeighted q a (B-a) (fun t=>w (t:ℝ))-J)+(J-G/(q:ℝ)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hProw hE)

#print axioms pratt_seed_companion_good_row_exact_cut
end
end Pratt
