import Suite.PrattResumeIteratesSeedM1Assemble
import Suite.PrattResumeIteratesSeedM1LiteralRows

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Companion fixed-depth first moment for the genuine restricted prime
paths. The only analytic hypothesis is the literal manuscript P. -/
theorem pratt_seed_companion_M1 (hP : PrattProgressionP) (k : ℕ) (θ b D : ℝ)
    (hk : 0<k) (hθ : 0<θ) (hθ1 : θ<1) (hb : 0<b) (hD : 0<D) :
    ∃ C : ℝ,0≤C ∧∀ᶠ P : ℕ in atTop,∀ A : Finset ℕ,
      (∀ q∈A,q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ (q:ℝ)≤(P:ℝ)^(θ^k)) →
      let V := Real.log (P:ℝ)
      let s := ∑ q∈A,1/(q:ℝ)
      let J := ∑ q∈A,prattSeedSpreadG k θ (Real.log (q:ℝ)/V)/(q:ℝ)
      |(∑ p∈prattSeedPrimeDyad P,((prattFixedOriginalWords P A θ k p).card:ℝ))-((P:ℝ)/V)*J|≤
        ((P:ℝ)/V)*C*(s*V^(-(1/20:ℝ))+V^(1-D)) := by
  obtain ⟨J,H,K,hJ,hH,hK,hRows⟩ := pratt_seed_m1_literal_P_all_rows hP k θ b D hθ hθ1 hb hD
  obtain ⟨U,hU,hPref⟩ := pratt_seed_companion_actual_prefix_suffix θ b hθ hθ1 hb
  let d := ⌈1/b⌉₊
  let W := (((2*d)^k:ℕ):ℝ)
  let S := (max 1 U)^k
  let C := (k:ℝ)*(J*S+(max W H)^2*K)
  have hW : 0≤W := by dsimp [W]; positivity
  have hS : 0≤S := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hRows,hPref,eventually_ge_atTop (2:ℕ)] with P hR hPF hP2
  intro A hA
  dsimp only
  let V := Real.log (P:ℝ)
  let s := ∑ q∈A,1/(q:ℝ)
  let δ := V^(-(1/20:ℝ))
  let T := V^(1-D)
  have hP1 : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
  have hP0 := zero_lt_one.trans hP1
  have hV := Real.log_pos hP1
  have hδ := Real.rpow_nonneg hV.le (-(1/20:ℝ))
  have hT := Real.rpow_nonneg hV.le (1-D)
  have hs : 0≤s := Finset.sum_nonneg (fun _ _=>by positivity)
  obtain ⟨E,hEm,hRR⟩ := hR
  have hZ : (P:ℝ)^(θ^k)≤(P:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1.le
      (pow_le_one₀ hθ.le hθ1.le : θ^k≤1)
  have hA' : A⊆prattSpreadAllPrimes P := by
    intro q hq
    obtain ⟨hQ,_,hU⟩ := hA q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ.two_le,by
      have HH : (q:ℝ)≤(P:ℝ) := hU.trans hZ
      have HH' : q≤P := by exact_mod_cast HH
      omega⟩,hQ⟩
  have hAexp : ∀ q∈A,P≤q^d := by
    intro q hq
    have hD' := Nat.le_ceil (1/b)
    change 1/b≤(d:ℝ) at hD'
    have hE : 1≤b*(d:ℝ) := ((div_le_iff₀ hb).mp hD').trans_eq (by ring)
    have HE := Real.rpow_le_rpow_of_exponent_le hP1.le hE
    rw [Real.rpow_one,Real.rpow_mul hP0.le,Real.rpow_natCast] at HE
    exact_mod_cast HE.trans (pow_le_pow_left₀ (Real.rpow_nonneg hP0.le _) (hA q hq).2.1 _)
  have hD0 : 0<d := Nat.ceil_pos.mpr (by positivity)
  have hCard (j : ℕ) (hj : j<k) (q : ℕ) (hq : q∈prattSpreadAllPrimes P) :
      ((prattFixedSpreadWords A θ j q).card:ℝ)≤W := by
    have hqU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    exact Nat.cast_le.mpr ((pratt_fixed_spread_bounded_prefixes A θ P d hP2 hAexp j q hqU).trans
      (Nat.pow_le_pow_right (by omega : 0<2*d) hj.le))
  have hWpref (j : ℕ) (hj : j<k) :
      (∑ q∈prattSpreadAllPrimes P,((prattFixedSpreadWords A θ j q).card:ℝ)/(q:ℝ))≤S*s :=
    (hPF.1 A j (fun q hq=>(hA q hq).2.1)).trans
      (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hU.le (le_max_right 1 U) j).trans
          (pow_le_pow_right₀ (le_max_left 1 U) hj.le)) hs)
  have hCore := pratt_seed_companion_first_moment_assemble P k θ b A E W S J H δ (K*T)
    hθ.le hk (by omega) hW hS hJ hH hδ (mul_nonneg hK hT) hA'
    (fun q hq=>(hA q hq).2) hCard hWpref hEm
    (fun q hq hqS=>(hRR q hq hqS).1) (fun q hq hqS=>(hRR q hq hqS).2.1)
    (fun j hj hjk q hq hqS=>((hRR q hq hqS).2.2 j hj hjk).1)
    (fun j hj hjk q hq hqS=>((hRR q hq hqS).2.2 j hj hjk).2)
  apply hCore.trans
  have hA₁ : 0 ≤ (J*S)*T := mul_nonneg (mul_nonneg hJ hS) hT
  have hA₂ : 0 ≤ ((max W H)^2*K)*(s*δ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hK) (mul_nonneg hs hδ)
  have hX : 0≤((P:ℝ)/V)*(k:ℝ) := by dsimp [V]; positivity
  calc
    _ ≤ ((P:ℝ)/V)*(k:ℝ)*(J*δ*(S*s)+(max W H)^2*(K*T) +
      ((J*S)*T+((max W H)^2*K)*(s*δ))) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (add_nonneg hA₁ hA₂)) hX
    _ = _ := by dsimp only [C,V,s,δ,T]; ring

#print axioms pratt_seed_companion_M1
end
end Pratt
