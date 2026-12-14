import Suite.PrattResumeIteratesSeedM1NormGood
import Suite.PrattResumeIteratesSeedGlobalPBand
import Suite.PrattResumeIteratesSeedTopRaw
import Suite.PrattResumeIteratesSeedCellRange

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

private theorem seed_top_scaled_from_abs (p q M d : ℝ) (hp : 0<p) (hq : 0<q) :
    |M-p/q|≤d*(p/q) → |M/p-1/q|≤d/q := by
  intro h
  rw [show M/p-1/q=(M-p/q)/p by field_simp [hp.ne',hq.ne'] <;> ring_nf <;> simp,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right h hp.le).trans_eq (by
    field_simp [hp.ne',hq.ne'] <;> ring)

/-- Direct literal P gives simultaneous quantified good and exceptional
errors at every interior level and on the actual top row. -/
theorem pratt_seed_m1_literal_P_all_rows (hP : PrattProgressionP) (k : ℕ) (θ b D : ℝ)
    (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) (hD : 0<D) :
    ∃ J H K : ℝ,0≤J ∧ 0≤H ∧ 0≤K ∧∀ᶠ P : ℕ in atTop,
      ∃ E : Finset ℕ,
        (∑ q∈E,1/(q:ℝ))≤K*(Real.log (P:ℝ))^(1-D) ∧
      ∀ q∈prattSpreadAllPrimes P, (P:ℝ)^b≤(q:ℝ) →
        let δ := (Real.log (P:ℝ))^(-(1/20:ℝ))
        let T := prattSeedCompanionTopLift P θ q/((P:ℝ)/Real.log (P:ℝ))-prattSeedM1Row P θ 1 q
        (q∉E → |T|≤J*δ/(q:ℝ)) ∧
        (q∈E → |T|≤H/(q:ℝ)) ∧
        (∀ j : ℕ,1≤j → j<k →
          let I := prattFixedSpreadLift P θ (prattSeedM1Row P θ j) q-prattSeedM1Row P θ (j+1) q
          (q∉E → |I|≤J*δ/(q:ℝ)) ∧ (q∈E → |I|≤H/(q:ℝ))) := by
  have hθinv : 1<1/θ := (lt_div_iff₀ hθ).mpr (by simpa using hθ1)
  let η := min (1/2:ℝ) ((1/θ-1)/2)
  have hη : 0<η := lt_min (by norm_num) (by linarith)
  have hη1 : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηgap : 1+η<1/θ := by
    have H := min_le_right (1/2:ℝ) ((1/θ-1)/2)
    dsimp only [η]
    linarith
  have hθη : θ*(1+η)≤1 := by
    have H := mul_le_mul_of_nonneg_left hηgap.le hθ.le
    rwa [show θ*(1/θ)=1 by field_simp [hθ.ne']] at H
  let R := 2/b+3
  have hRb : 2/b≤R := by dsimp [R]; linarith
  have hR : 1+η<R := by
    have H : 0<2/b := by positivity
    dsimp [R]
    linarith
  have hR0 : 0<R+2 := by linarith
  obtain ⟨C,K,hC,hK,hBand⟩ := pratt_seed_literal_P_global_high_band hP b η R D hb hη hη1 hR hD
  obtain ⟨U,hU,hRows⟩ := pratt_seed_companion_true_successor_rows θ b hθ hθ1 hb
  let B := 1+∑ j∈Finset.range (k+2),|prattSeedSpreadG j 1 b|
  have hB : 0≤B := add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
  have hB' (j : ℕ) (hj : j<k+2) : prattSeedSpreadG j 1 b≤B := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f:=fun j=>|prattSeedSpreadG j 1 b|)
      (fun i _=>abs_nonneg _) (Finset.mem_range.mpr hj)).trans ?_)
    exact le_add_of_nonneg_left zero_le_one
  let J₁ := 3*C*b^(-(1/20:ℝ))+2*Real.log 2
  let J₂ := C*b^(-(1/20:ℝ))*B*(R+2)+4*B/b
  let J := J₁+J₂
  let H := (U+1)+B*(U+1)
  have hJ₁ : 0≤J₁ := by dsimp [J₁]; positivity
  have hJ₂ : 0≤J₂ := by dsimp [J₂]; positivity
  have hJ : 0≤J := add_nonneg hJ₁ hJ₂
  have hH : 0≤H := by dsimp [H]; positivity
  refine ⟨J,H,K,hJ,hH,hK,?_⟩
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (pratt_seed_companion_lower_cell_room θ η hθ hη.le hηgap)
  have hNat : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ' := ((tendsto_rpow_atTop hb).comp hNat).eventually_ge_atTop (Q:ℝ)
  have hV' := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1:ℝ)
  filter_upwards [hBand,hRows,hQ',hV',eventually_ge_atTop (2:ℕ)] with P hBandP hRowsP hPQ hV hP2
  obtain ⟨E,_,hEm,hGood⟩ := hBandP
  refine ⟨E,hEm,?_⟩
  intro q hq hqB
  dsimp only
  change 1≤Real.log (P:ℝ) at hV
  change (Q:ℝ)≤(P:ℝ)^b at hPQ
  let V := Real.log (P:ℝ)
  let δ := V^(-(1/20:ℝ))
  let X := (P:ℝ)/V
  have hP1 : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
  have hP0 := zero_lt_one.trans hP1
  have hV0 := Real.log_pos hP1
  have hX : 0<X := div_pos hP0 hV0
  have hδ : 0≤δ := Real.rpow_nonneg hV0.le _
  have ⟨hqI,hqP⟩ := Finset.mem_filter.mp hq
  have hqU : q≤2*P := (Finset.mem_Icc.mp hqI).2
  have hq1 : (1:ℝ)<q := by exact_mod_cast hqP.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hqM : q∈prattSeedPModuliBand b P := Finset.mem_filter.mpr ⟨hq,hqB⟩
  have hqQ : Q≤q := by exact_mod_cast hPQ.trans hqB
  have hqlog := Real.log_le_log (Real.rpow_pos_of_pos hP0 b) hqB
  rw [Real.log_rpow hP0] at hqlog
  have hUp : 2*(P:ℝ)≤(q:ℝ)^R := by
    calc
      _ ≤ (P:ℝ)^(2:ℕ) := by
        have HH : (2:ℝ)≤P := by exact_mod_cast hP2
        simpa only [pow_two] using mul_le_mul_of_nonneg_right HH hP0.le
      _ = (P:ℝ)^(2:ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (P:ℝ)^(b*R) := by
        apply Real.rpow_le_rpow_of_exponent_le hP1.le
        have H := (div_le_iff₀ hb).mp hRb
        linarith
      _ = ((P:ℝ)^b)^R := Real.rpow_mul hP0.le _ _
      _ ≤ (q:ℝ)^R := Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hqB (by linarith)
  have hTopCut (hh : (q:ℝ)≤(P:ℝ)^θ) : (q:ℝ)^(1+η)≤(P:ℝ) := by
    calc
      _ ≤ ((P:ℝ)^θ)^(1+η) := Real.rpow_le_rpow hq0.le hh (by linarith)
      _ = (P:ℝ)^(θ*(1+η)) := (Real.rpow_mul hP0.le _ _).symm
      _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1.le hθη
  have hGtop : prattSeedM1Row P θ 1 q=if (q:ℝ)≤(P:ℝ)^θ then 1/(q:ℝ) else 0 := by
    simp only [prattSeedM1Row,pow_one,prattSeedCompanionG,Nat.sub_self,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  have hTopG (hNot : q∉E) :
      |prattSeedCompanionTopLift P θ q/X-prattSeedM1Row P θ 1 q|≤J*δ/(q:ℝ) := by
    rw [hGtop]
    unfold prattSeedCompanionTopLift
    split_ifs with h
    · have hG := pratt_seed_top_relative_from_good_modulus P q η R C hqP hC hP2 (hTopCut h) hUp (hGood q hqM hNot)
      have hN : (P:ℝ)/((q:ℝ)*V)=X/(q:ℝ) := by dsimp only [X]; ring
      change |(prattSeedDyadicAPCount P q:ℝ)-(P:ℝ)/((q:ℝ)*V)|≤_ at hG
      rw [hN] at hG
      apply (seed_top_scaled_from_abs _ _ _ _ hX hq0 hG).trans
      apply div_le_div_of_nonneg_right _ hq0.le
      have hA := Real.rpow_le_rpow_of_nonpos (mul_pos hb hV0) hqlog (by norm_num : (-(1/20:ℝ))≤0)
      rw [Real.mul_rpow hb.le hV0.le] at hA
      have hB : ((Real.log (P:ℝ))⁻¹:ℝ)≤δ := by
        change V⁻¹≤V^(-(1/20:ℝ))
        rw [←Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
      have hLog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
      calc
        _ ≤ 3*C*(b^(-(1/20:ℝ))*δ)+(2*Real.log 2)*δ := add_le_add
          (mul_le_mul_of_nonneg_left hA (by positivity))
          (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hB (by positivity))
        _ = J₁*δ := by dsimp only [J₁]; ring
        _ ≤ J*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ₂) hδ
    · simp only [zero_div,sub_zero,abs_zero]; positivity
  have hTopB (_ : q∈E) :
      |prattSeedCompanionTopLift P θ q/X-prattSeedM1Row P θ 1 q|≤H/(q:ℝ) := by
    have hC₀ := hRowsP.2 q hq hqB
    have hQtop : 0≤prattSeedCompanionTopLift P θ q := by
      unfold prattSeedCompanionTopLift
      split_ifs <;> positivity
    have hEtop : U*(P:ℝ)/((q:ℝ)*V)/X=U/(q:ℝ) := by
      dsimp [X]; field_simp [hq0.ne',hV0.ne',hP0.ne'] <;> ring
    have hUtop := (div_le_div_of_nonneg_right hC₀ hX.le).trans_eq hEtop
    rw [hGtop]
    have hUp' : (if (q:ℝ)≤(P:ℝ)^θ then 1/(q:ℝ) else 0)≤1/(q:ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    have hNon : 0≤(if (q:ℝ)≤(P:ℝ)^θ then 1/(q:ℝ) else 0) := by split_ifs <;> positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hQtop hX.le),abs_of_nonneg hNon]
    exact ((add_le_add hUtop hUp').trans_eq (by ring)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq0.le)
  refine ⟨hTopG,hTopB,?_⟩
  intro j hj hJlt
  constructor
  · intro hNot
    obtain ⟨haP,haLog⟩ := hQ q hqQ
    have huP : ((⌊(P:ℝ)^(θ^j)⌋₊:ℕ):ℝ)≤(q:ℝ)^R := by
      apply (Nat.floor_le (by positivity)).trans
      apply pratt_seed_companion_upper_cell_room (P:ℝ) (q:ℝ) b θ R j hP1.le hb hθ.le hθ1.le _ hqB
      exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) hb.le).trans hRb
    refine (pratt_seed_m1_normal_good P q j θ η R C b B hqP (by omega) hθ hθ1.le hη hR hC hj hb hB
      (hB' j (by omega)) (hB' (j+1) (by omega)) hqB hV (hGood q hqM hNot) haP huP haLog).trans ?_
    change J₂*δ/(q:ℝ)≤J*δ/(q:ℝ)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ₁) hδ) hq0.le
  · intro hIn
    refine (pratt_seed_m1_bad_bound P θ b B U j q (by omega) hb hθ.le hθ1.le hqB hB hU.le
      (hB' j (by omega)) (hB' (j+1) (by omega)) (hRowsP.1 q hq hqB)).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hq0.le

#print axioms pratt_seed_m1_literal_P_all_rows
end
end Pratt
