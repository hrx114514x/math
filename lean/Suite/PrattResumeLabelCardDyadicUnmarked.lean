import Suite.PrattResumeLabelCardUnmarkedBaseDensity
import Suite.PrattResumeLabelUnmarkedGeometricBound
import Suite.PrattResumeLabelUnmarkedBudget
import Suite.PrattResumeLabelUnmarkedNumericScales
import Suite.PrattResumeLabelUnmarkedAllowedSubpower
import Suite.PrattResumeLabelUnmarkedModelExact
import Suite.PrattResumeLabelModelAffineInterval
import Suite.PrattResumeLabelCramerBound

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

private noncomputable def prattLabelStableRealIte (p : Prop) (a b : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) a b

private theorem pratt_label_stable_real_ite (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then a else b)=prattLabelStableRealIte p a b := by
  by_cases h : p <;> simp [prattLabelStableRealIte,h]

private theorem pratt_label_unmarked_prime_cutoff_as_log (X d : ℕ) (hX : 0<X) (hd : 0<d)
    (hU : 4≤Real.log (X:ℝ))
    (hCut : (d:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ)))) :
    let U := Real.log (X:ℝ)
    let Q := (X:ℝ)/(d:ℝ)
    let s := Real.log Q
    Real.sqrt U≤s ∧ s≤U ∧
      (prattLabelModelLength X d:ℝ)≤2*Q ∧ Real.exp s=Q := by
  dsimp only
  let U := Real.log (X:ℝ)
  let Q := (X:ℝ)/(d:ℝ)
  let s := Real.log Q
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hQ : 0<Q := div_pos hXp hdp
  have hL : Real.exp (Real.sqrt U)≤Q := by
    apply (le_div_iff₀ hdp).mpr
    have HH := mul_le_mul_of_nonneg_left hCut (Real.exp_pos (Real.sqrt U)).le
    change _≤Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U)) at HH
    rw [show Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U))=
      (X:ℝ)*(Real.exp (Real.sqrt U)*Real.exp (-Real.sqrt U)) by ring,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at HH
    exact HH
  have hS : Real.sqrt U≤s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hSU : s≤U := Real.log_le_log hQ (by
    unfold Q
    exact (div_le_self hXp.le (by exact_mod_cast hd)))
  have hQ₁ : 1≤Q := (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg U)).trans hL
  have hN := (abs_le.mp (pratt_label_model_affine_length_error X d hX hd)).2
  change (prattLabelModelLength X d:ℝ)-Q≤1 at hN
  exact ⟨hS,hSU,by linarith only [hQ₁,hN],Real.exp_log hQ⟩

/-- Both source unmarked estimates in their original strict-left dyad.
The Cramér sum is divided by U as in the manuscript. -/
theorem pratt_label_dyadic_unmarked_card (j : ℕ) (C θ κ a B : ℝ) (k : ℕ)
    (hC : 2≤C) (hκ : 0<κ) (hκθ : κ<θ) (hθ : θ<1/2) (ha : 0<a) (hB : 1≤B)
    (hγ : a<(θ-κ)*Real.log C/Real.log (8*C)) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ d : ℕ, 0<d → (d:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt U) → d.primeFactors.card≤j →
      let S := prattLabelAllBands C θ κ U
      let s := Real.log ((X:ℝ)/d)
      let P := (Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X)
      let I := P.filter (fun m=>(prattLabelOccupied C κ U S m).card<k)
      (((I.filter (fun m=>(d*m+1).Prime)).card):ℝ)≤K*((X:ℝ)/d)*U^(-a)/s ∧
      (∑ m∈I,prattLabelCramer (U^B) (d*m+1))/U≤K*((X:ℝ)/d)*U^(-a)/s := by
  classical
  let γ := (θ-κ)*Real.log C/Real.log (8*C)
  let ε := min 1 (γ-a)/2
  have hε : 0<ε := div_pos (lt_min (by norm_num) (sub_pos.mpr hγ)) (by norm_num)
  have hε₁ : ε≤1 := by have := min_le_left 1 (γ-a); unfold ε; linarith
  have hε₂ : ε≤γ-a := by have := min_le_right 1 (γ-a); unfold ε; linarith
  let D := Real.exp (4*prattLabelMertensError)*Real.exp ((Real.log C)^2/Real.log (8*C))*C^k
  let G := prattLabelGeometricSieveConstant
  let R := Real.exp 8*(1+B)
  let J := (2:ℝ)^(j+1)
  let Lp := G*D*(32*J)
  let Lm := G*D*J
  let K := (2*Lp+4)+(2*Lm+4*R)
  have hD : 0<D := by unfold D; positivity
  have hG : 0<G := Real.exp_pos _
  have hR : 0<R := by unfold R; positivity
  have hLp : 0≤Lp := by unfold Lp; positivity
  have hLm : 0≤Lm := by unfold Lm; positivity
  have hK : 0<K := by unfold K; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hExp := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hκ)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog.eventually (eventually_ge_atTop (4:ℝ)),
    hLog.eventually (pratt_label_unmarked_numeric_scales θ B (a+1) hθ hB (by linarith)),
    hLog.eventually (pratt_label_legal_eventual C θ κ hC hκθ),
    hLog.eventually (pratt_label_unmarked_allowed_subpower C θ κ ε k hC hκθ hε),
    hLog.eventually (hExp.eventually (eventually_ge_atTop (2:ℝ)))] with X hX hU HH HL HA HE
  dsimp only
  intro d hd hCut hCard
  let U := Real.log (X:ℝ)
  let Q := (X:ℝ)/(d:ℝ)
  let s := Real.log Q
  let S := prattLabelAllBands C θ κ U
  let A := ((prattLabelSmallAllowedSets S k).card:ℝ)
  let z := Real.exp (s/32)
  let w := U^B
  let N := prattLabelModelLength X d
  let q := prattLabelModelStart X d
  let P := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  let Z := ((⌈z^4⌉₊:ℕ):ℝ)^2
  let V := prattLabelModelWeight (prattLabelModelPrimes w)
  let T (m : ℕ) := (prattLabelOccupied C κ U S m).card<k
  have hU₀ : 0<U := by change 4≤U at hU; linarith
  have hU₁ : 1≤U := by change 4≤U at hU; linarith
  obtain ⟨hS,hSU,hN,hEQ⟩ := pratt_label_unmarked_prime_cutoff_as_log X d hX hd hU hCut
  obtain ⟨hz,hzx,hwz,hzθ,hZ⟩ := HH.2 s hS hSU
  change Z≤4*Real.exp s*U^(-(a+1))/s at hZ
  rw [hEQ] at hZ
  have hs : 0<s := (Real.sqrt_pos.2 hU₀).trans_le hS
  have hQ : 0≤Q := by unfold Q; positivity
  have hUa : 1≤U^κ := Real.one_le_rpow hU₁ hκ.le
  have hw : 2≤w := (show 2≤U by change 4≤U at hU; linarith).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hU₁ hB)
  have hP (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hCover : ∀ i∈S,prattLabelBand C κ U i⊆P := by
    intro i hi p hp
    obtain ⟨hpP,hpLo,hpHi⟩ := (pratt_label_band_mem C κ U i p).mp hp
    have hi' := (pratt_label_all_bands_exact C θ κ U i hC hU₀ HL).mp hi
    have hh : (p:ℝ)≤z := hpHi.trans ((Real.exp_le_exp.mpr hi').trans hzθ)
    have hh' : p≤⌊z⌋₊ := Nat.le_floor hh
    have hLo : 2<(p:ℝ) := by
      refine lt_of_le_of_lt ?_ hpLo
      have H : U^κ≤prattLabelBandStart C κ U i := by
        unfold prattLabelBandStart
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by linarith : 1≤8*C) : 1≤(8*C)^i) (Real.rpow_nonneg hU₀.le κ)
      exact HE.trans (Real.exp_le_exp.mpr H)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hh'),hpP⟩,
      Nat.succ_le_iff.mpr (by exact_mod_cast hLo)⟩
  have hsiftP (x : ℕ) (hx : x<N) (hpr : (d*(q+x)+1).Prime) (p : ℕ) (hp : p∈P) :
      ¬p∣d*(q+x)+1 := by
    intro hdiv
    have H : q+x∈(Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X) := by
      rw [pratt_label_model_affine_interval X d hX hd]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr hx,rfl⟩
    have hpX : p<X := by
      have Hp' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      have Hr : (p:ℝ)≤z := (show (p:ℝ)≤⌊z⌋₊ by exact_mod_cast Hp').trans (Nat.floor_le (by linarith : 0≤z))
      have HT := Hr.trans_lt hzx
      change (p:ℝ)<Real.exp (Real.log (X:ℝ)) at HT
      rw [Real.exp_log (by exact_mod_cast hX : 0<(X:ℝ))] at HT
      exact_mod_cast HT
    rcases (Nat.dvd_prime hpr).mp hdiv with h|h
    · exact (hP p hp).ne_one h
    · exact (Nat.ne_of_lt (hpX.trans (Finset.mem_filter.mp H).2.1)) h
  have hpSieve := pratt_label_unmarked_geometric_bound C θ κ U z d q N k (fun _=>True)
    (fun x=>(d*(q+x)+1).Prime) hC hU₀ hUa hz hCover (fun x hx hT p hp _=>hsiftP x hx hT p hp)
  let Cp : ℝ := ((∑ x∈Finset.range N,if (d*(q+x)+1).Prime ∧ T (q+x) then (1:ℤ) else 0 : ℤ):ℝ)
  have hbP := pratt_label_sift_base_full z d
  dsimp only at hpSieve
  simp only [pratt_label_stable_real_ite] at hpSieve hbP
  rw [hbP] at hpSieve
  have hPrime : Cp≤(2*Lp+4)*Q*U^(-a)/s := by
    have Hp : prattLabelPrimeBaseDensity z d≤(32*J)/s := by
      have H := pratt_label_unmarked_prime_base_card j z d hz hd hCard
      unfold z at H
      rw [Real.log_exp] at H
      exact H.trans_eq (by unfold J; ring)
    have hpB : Cp≤A*((N:ℝ)*(Lp/s)*U^(-γ)+4*Q*U^(-(a+1))/s) := by
      refine hpSieve.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hZ) (by positivity : 0≤A))
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hp
          (mul_nonneg (by positivity : 0≤(N:ℝ)) hG.le)) hD.le) (Real.rpow_nonneg hU₀.le (-γ))
      exact H.trans_eq (by unfold Lp; ring)
    exact hpB.trans (pratt_label_unmarked_budget a γ ε U Q s N A Lp 4 hU₁ hQ hs
      (by positivity) hN (by positivity) HA hLp (by norm_num) hε₂ hε₁)
  let Tm (x : ℕ) := ∀ p∈prattLabelModelPrimes w,¬p∣d*(q+x)+1
  have hmSieve := pratt_label_unmarked_geometric_bound C θ κ U z d q N k
    (fun p=>(p:ℝ)≤w) Tm hC hU₀ hUa hz hCover (by
      intro x hx hT p hp hpw
      exact hT p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hpw)),hP p hp⟩))
  let Cm : ℝ := ((∑ x∈Finset.range N,if Tm x ∧ T (q+x) then (1:ℤ) else 0 : ℤ):ℝ)
  have hbM := pratt_label_sift_base_restrict z w d (by linarith : 0≤w) hwz
  dsimp only at hmSieve
  simp only [pratt_label_stable_real_ite] at hmSieve hbM
  rw [hbM] at hmSieve
  have hV₀ : 0≤V := pratt_label_model_prime_weight_nonneg _ (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hVB : V/U≤R := by
    have H := (pratt_label_cramer_bound w hw 1).2
    rw [pratt_label_model_avoidance_exact] at H
    have hA : ∀ p∈prattLabelModelPrimes w,¬p∣1 :=
      fun p hp HH=>(Finset.mem_filter.mp hp).2.ne_one (Nat.dvd_one.mp HH)
    rw [if_pos hA] at H
    unfold w at H
    rw [Real.log_rpow hU₀] at H
    have hlog := Real.log_le_sub_one_of_pos hU₀
    have HB0 : 0≤B := by linarith
    have hAux := mul_le_mul_of_nonneg_left hlog HB0
    have hWU : 1+B*Real.log U≤(1+B)*U := by nlinarith only [hAux,hU₁,HB0]
    apply (div_le_iff₀ hU₀).mpr
    exact H.trans ((mul_le_mul_of_nonneg_left hWU (Real.exp_pos _).le).trans_eq (by unfold R; ring))
  have hModel : (V/U)*Cm≤(2*Lm+4*R)*Q*U^(-a)/s := by
    have HP := pratt_label_unmarked_model_base_card j w d hd hCard
    have Hbase : V*prattLabelPrimeBaseDensity w d/U≤J/s :=
      (div_le_div_of_nonneg_right HP hU₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs hSU)
    have Hmod : (V/U)*Cm≤A*((N:ℝ)*(Lm/s)*U^(-γ)+(4*R)*Q*U^(-(a+1))/s) := by
      have Hm := mul_le_mul_of_nonneg_left hmSieve (div_nonneg hV₀ hU₀.le)
      change _≤(V/U)*(A*((N:ℝ)*G*prattLabelPrimeBaseDensity w d*D*U^(-γ)+Z)) at Hm
      refine Hm.trans ?_
      rw [show (V/U)*(A*((N:ℝ)*G*prattLabelPrimeBaseDensity w d*D*U^(-γ)+Z))=
        A*((N:ℝ)*G*D*U^(-γ)*(V*prattLabelPrimeBaseDensity w d/U)+(V/U)*Z) by ring]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact (mul_le_mul_of_nonneg_left Hbase (by positivity)).trans_eq (by unfold Lm; ring)
      · exact (mul_le_mul hVB hZ (by positivity) hR.le).trans_eq (by ring)
    exact Hmod.trans (pratt_label_unmarked_budget a γ ε U Q s N A Lm (4*R) hU₁ hQ hs
      (by positivity) hN (by positivity) HA hLm (by positivity) hε₂ hε₁)
  let I := ((Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X)).filter T
  change (((I.filter (fun m=>(d*m+1).Prime)).card):ℝ)≤K*Q*U^(-a)/s ∧
    (∑ m∈I,prattLabelCramer w (d*m+1))/U≤K*Q*U^(-a)/s
  have hKP : 2*Lp+4≤K := by unfold K; linarith
  have hKM : 2*Lm+4*R≤K := by unfold K; linarith
  have hPwide := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKP hQ)
    (Real.rpow_nonneg hU₀.le (-a))
  have hMwide := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKM hQ)
    (Real.rpow_nonneg hU₀.le (-a))
  constructor
  · have H : (((I.filter (fun m=>(d*m+1).Prime)).card):ℝ)=Cp := by
      unfold I Cp
      rw [Finset.filter_filter,Finset.card_filter]
      push_cast
      rw [pratt_label_model_affine_interval_sum X d hX hd
        (fun m=>if T m ∧ (d*m+1).Prime then (1:ℝ) else 0)]
      simp only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,q,N,and_comm]
    rw [H]
    exact hPrime.trans (div_le_div_of_nonneg_right hPwide hs.le)
  · have HM : (∑ m∈I,prattLabelCramer w (d*m+1))/U=(V/U)*Cm := by
      unfold I Cm
      rw [Finset.sum_filter]
      rw [pratt_label_model_affine_interval_sum X d hX hd
        (fun m=>if T m then prattLabelCramer w (d*m+1) else 0)]
      rw [div_eq_mul_inv,Finset.sum_mul]
      simp only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [pratt_label_model_avoidance_exact]
      change (if T (q+x) then (if Tm x then V else 0) else 0)*U⁻¹=
        (V/U)*(if Tm x ∧ T (q+x) then (1:ℝ) else 0)
      by_cases hT : T (q+x) <;> by_cases hm : Tm x <;> simp [hT,hm,div_eq_mul_inv]
    rw [HM]
    exact hModel.trans (div_le_div_of_nonneg_right hMwide hs.le)

#print axioms pratt_label_dyadic_unmarked_card
end
end Pratt
