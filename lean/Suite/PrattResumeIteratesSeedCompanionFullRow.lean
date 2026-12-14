import Suite.PrattResumeIteratesSeedCompanionReplace
import Suite.PrattResumeIteratesSeedAPModelKernel

namespace Pratt
open Set MeasureTheory Classical
open scoped Interval
noncomputable section
set_option maxHeartbeats 7000000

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

/-- Literal companion fixed-depth weighted progression row with its
integer endpoint primitive. It includes the true P error, a finite
mesh term and the x/log x derivative correction. No residue estimate
outside P's specified q-window is used. -/
theorem pratt_seed_companion_P_weighted_full (hP : PrattProgressionP)
    (η R D : ℝ) (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) :
    ∃ C : ℝ,0≤C ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤C*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ p, p.Prime → Q<p → p≤2*Q → p∉E →
          ∀ (j a n : ℕ) (Z : ℝ), 1≤j → 1<a → 1≤Real.log (a:ℝ) →
          (p:ℝ)^(1+η)≤a → ((a+n:ℕ):ℝ)≤(p:ℝ)^R → ((a+n:ℕ):ℝ)≤Z →
            let w (t : ℝ) := prattSeedCompanionG j Z t/t
            let J := (prattSeedCompanionG (j+1) Z (a:ℝ)-
              prattSeedCompanionG (j+1) Z ((a+n:ℕ):ℝ))/(p:ℝ)
            |prattEarlyProgressionWeighted p a n (fun t=>w (t:ℝ))-J|≤
              (C*(Real.log (p:ℝ))^(-(1/20:ℝ)))*prattSeedCompanionG j Z (a:ℝ)*(R+2)/(p:ℝ)+
              (w (a:ℝ)-w ((a+n:ℕ):ℝ))/((p:ℝ)*Real.log (a:ℝ))+J/Real.log (a:ℝ) := by
  obtain ⟨C,hC,Q₀,hQ₀⟩ := pratt_seed_companion_P_weighted_replacement hP η R D hη hη1 hR hD
  refine ⟨C,hC,Q₀,?_⟩
  intro Q hQ
  obtain ⟨E,hE,hEC,hG⟩ := hQ₀ Q hQ
  refine ⟨E,hE,hEC,?_⟩
  intro p hp hQp hpQ hpE j a n Z hj ha hLa hLo hUp hZ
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
  have HB := hG p hp hQp hpQ hpE j a n Z hj ha hLa hLo hUp hZ
  change |S-M|≤_ at HB
  change |S-J|≤_
  have H₀ : |M-J|=J-M := by rw [←neg_sub,abs_neg,abs_of_nonneg H.1]
  have H₁ : S-J=(S-M)+(M-J) := by ring
  rw [H₁]
  apply (abs_add_le _ _).trans
  rw [H₀]
  exact (add_le_add HB H.2).trans_eq (by ring)

#print axioms pratt_seed_companion_P_weighted_full
end
end Pratt

