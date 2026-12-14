import Suite.PrattResumeEarlyParallelMarkov
import Suite.PrattResumeHarmonicBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- The true intermediate-link row with a weaker but still
stretched-exponential sparse exception. Obtained from the direct
distinct high moment; no moderate-progression exceptional estimate. -/
theorem pratt_early_sparse_intermediate_from_moment :
    ∃ c : ℝ,0<c ∧ ∀ᶠ Q : ℕ in atTop,
      ∃ E : Finset ℕ,E⊆(Finset.Ioc Q (2*Q)).filter Nat.Prime ∧
      (E.card:ℝ)≤(Q:ℝ)*Real.exp (-c*(Real.log (Q:ℝ))^(1/16:ℝ)) ∧
      ∀ q, q.Prime → Q<q→q≤2*Q→q∉E→∀ A : Finset ℕ,
        (∀ m∈A, (m*q+1).Prime ∧ (Real.log (q:ℝ))^2<(m:ℝ) ∧
          Real.log (m:ℝ)≤(Real.log (q:ℝ))^(3/4:ℝ)) →
        (∑ m∈A,1/(m:ℝ))≤(Real.log (Q:ℝ))^(-(1/32:ℝ)) := by
  let c := Real.log 2/2
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let C := 10000*Real.exp 12
  have hC : 0<C := by dsimp [C]; positivity
  have hC2 : 100000≤C := by
    have H := Real.add_one_le_exp (12:ℝ)
    dsimp [C]
    linarith
  refine ⟨c,hc,?_⟩
  have hNat : Tendsto (fun Q : ℕ=>(Q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hO := ((isLittleO_log_rpow_atTop (r:=(1/16:ℝ)) (by norm_num)).comp_tendsto hL).bound
    (show 0<1/(2*C) by positivity)
  have hX := ((tendsto_rpow_neg_atTop (y:=(3/32:ℝ)) (by norm_num)).comp hL).eventually_le_const
      (show (0:ℝ)<1/32 by norm_num)
  have hY := ((tendsto_rpow_neg_atTop (y:=(61/32:ℝ)) (by norm_num)).comp hL).eventually_le_const
      (show (0:ℝ)<1/2 by norm_num)
  have hLarge := ((tendsto_rpow_atTop (show (0:ℝ)<1/16 by norm_num)).comp hL).eventually_ge_atTop (4:ℝ)
  filter_upwards [hO,hX,hY,hLarge,hL.eventually_ge_atTop 4,hNat.eventually_ge_atTop (Real.exp (10000+Real.exp 2))]
    with Q hO hX hY hLarge hL4 hQ
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let k := ⌊L^(1/16:ℝ)⌋₊
  let v := L^(-(1/32:ℝ))/2
  let d := 1/L^2
  let T := ⌊Real.exp (2*L^(3/4:ℝ))⌋₊
  let S := (Finset.Icc 1 T).filter (fun m : ℕ=>L^2<(m:ℝ))
  let D := C*((k+1:ℕ):ℝ)*U/L
  let H := ∑ m∈S,1/(m:ℝ)
  let E₀ := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧ 2*v<prattEarlyIntermediateReciprocal S (Q+1+x))
  let E := E₀.image (fun x=>Q+1+x)
  change 4≤L at hL4
  have hL1 : 1≤L := by linarith
  have hL0 : 0<L := by linarith
  have hU : 0<U := Real.log_pos (by linarith only [hL4])
  have hQ1 : (1:ℝ)<Q := (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hQ
  have hQ0 := zero_lt_one.trans hQ1
  have hkU : (k:ℝ)≤L^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hkL : L^(1/16:ℝ)/2≤(k:ℝ) := by
    have H' := Nat.lt_floor_add_one (L^(1/16:ℝ))
    change 4≤L^(1/16:ℝ) at hLarge
    change L^(1/16:ℝ)<(k:ℝ)+1 at H'
    linarith only [H',hLarge]
  have hK1 : ((k+1:ℕ):ℝ)≤2*L^(1/16:ℝ) := by
    push_cast
    have hY₀ : 1≤L^(1/16:ℝ) := Real.one_le_rpow hL1 (by norm_num)
    linarith only [hkU,hY₀]
  have hO' : U≤(1/(2*C))*L^(1/16:ℝ) := by
    change ‖U‖≤(1/(2*C))*‖L^(1/16:ℝ)‖ at hO
    rwa [Real.norm_of_nonneg hU.le,Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hO
  have hD₀ : 0≤D := by dsimp only [D]; positivity
  have hD₁ : D≤L^(-(7/8:ℝ)) := by
    have H₁ := mul_le_mul hK1 hO' hU.le (by positivity : 0≤2*L^(1/16:ℝ))
    have H₂ := mul_le_mul_of_nonneg_left H₁ hC.le
    have HC : C*(2*L^(1/16:ℝ)*(1/(2*C)*L^(1/16:ℝ)))=L^(1/8:ℝ) := by
      rw [show (1/8:ℝ)=(1/16:ℝ)+1/16 by norm_num,Real.rpow_add hL0]
      field_simp [hC.ne']; ring
    have H₃ : C*((k+1:ℕ):ℝ)*U≤L^(1/8:ℝ) :=
      (show C*((k+1:ℕ):ℝ)*U≤C*(2*L^(1/16:ℝ)*(1/(2*C)*L^(1/16:ℝ))) by
        simpa only [mul_assoc] using H₂).trans_eq HC
    exact (div_le_div_of_nonneg_right H₃ hL0.le).trans_eq (by
      rw [show -(7/8:ℝ)=1/8-1 by norm_num,Real.rpow_sub hL0,Real.rpow_one])
  have hD1 : D≤1 := hD₁.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  have hDim : 100000*((k+1:ℕ):ℝ)*U≤L := by
    have H' := (div_le_iff₀ hL0).mp hD1
    exact ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 (by positivity : 0≤((k+1:ℕ):ℝ))) hU.le).trans
      (by simpa only [D,one_mul] using H'))
  have hv : 0<v := by dsimp [v]; positivity
  have hd : 0≤d := by dsimp [d]; positivity
  have hkd : (k:ℝ)*d≤v := by
    have HH := mul_le_mul_of_nonneg_right hkU hd
    have HH' : L^(1/16:ℝ)*d=L^(-(31/16:ℝ)) := by
      dsimp [d]
      rw [show -(31/16:ℝ)=1/16-2 by norm_num,Real.rpow_sub hL0,Real.rpow_two]
      ring
    have hy := hY
    change L^(-(61/32:ℝ))≤1/2 at hy
    have HY := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hL0.le (-(1/32:ℝ)))
    rw [←Real.rpow_add hL0,show -(61/32:ℝ)+ -(1/32:ℝ)= -(31/16:ℝ) by norm_num] at HY
    exact HH.trans (HH'.trans_le (HY.trans_eq (by dsimp only [v]; ring)))
  have hT1 : 1≤T := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
    (by push_cast; exact Real.one_le_exp (by positivity))
  have hT0 : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hT : (T:ℝ)≤Real.exp (2*L^(3/4:ℝ)) := Nat.floor_le (Real.exp_nonneg _)
  have hTCoeff : (T:ℝ)≤Real.exp (L^3) := hT.trans (Real.exp_le_exp.mpr (by
    have H' := Real.rpow_le_rpow_of_exponent_le hL1 (show (3/4:ℝ)≤2 by norm_num)
    rw [Real.rpow_two] at H'
    have HP := mul_le_mul_of_nonneg_right (show 2≤L by linarith) (sq_nonneg L)
    nlinarith only [H',HP]))
  have hS (m : ℕ) (hm : m∈S) : 0<m ∧ (m:ℝ)≤Real.exp (L^3) ∧ 1/(m:ℝ)≤d := by
    obtain ⟨hmI,hmL⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmT⟩ := Finset.mem_Icc.mp hmI
    exact ⟨hm1,(by exact_mod_cast hmT : (m:ℝ)≤T).trans hTCoeff,
      one_div_le_one_div_of_le (sq_pos_of_pos hL0) hmL.le⟩
  have hH₀ : 0≤H := Finset.sum_nonneg (fun _ _=>by positivity)
  have hH : H≤4*L^(3/4:ℝ) := by
    have HH := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : S⊆Finset.Icc 1 T)
      (fun _ _ _=>by positivity : ∀ m∈Finset.Icc 1 T, m∉S → 0≤1/(m:ℝ))).trans
      (pratt_harmonic_upper T (by omega))
    have H' := Real.log_le_log hT0 hT
    rw [Real.log_exp] at H'
    have H₁ := Real.one_le_rpow hL1 (show (0:ℝ)≤3/4 by norm_num)
    linarith only [HH,H',H₁]
  have hEta : D*H/v≤1/4 := by
    apply (div_le_iff₀ hv).mpr
    have H' := mul_le_mul hD₁ hH hH₀ (Real.rpow_nonneg hL0.le _)
    have H₁ : L^(-(7/8:ℝ))*(4*L^(3/4:ℝ))=4*L^(-(1/8:ℝ)) := by
      rw [mul_left_comm,←Real.rpow_add hL0,show -(7/8:ℝ)+3/4= -(1/8:ℝ) by norm_num]
    rw [H₁] at H'
    have hx := hX
    change L^(-(3/32:ℝ))≤1/32 at hx
    have H₂ := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hL0.le (-(1/32:ℝ)))
    rw [←Real.rpow_add hL0,show -(3/32:ℝ)+ -(1/32:ℝ)= -(1/8:ℝ) by norm_num] at H₂
    dsimp [v]
    linarith only [H',H₂]
  have hCard := pratt_early_distinct_parallel_markov Q k S v d hv hd hkd hQ hDim hS
  change (E₀.card:ℝ)≤2*(Q:ℝ)*D*(D*H/v)^k at hCard
  have hBound : (E.card:ℝ)≤(Q:ℝ)*Real.exp (-c*L^(1/16:ℝ)) := by
    apply (Nat.cast_le.mpr Finset.card_image_le).trans (hCard.trans ?_)
    have H' := pow_le_pow_left₀ (show 0≤D*H/v by positivity) hEta k
    have H₀ := mul_le_mul hD1 H' (pow_nonneg (by positivity : 0≤D*H/v) _) (by norm_num : (0:ℝ)≤1)
    have H₁ : 2*(1/4:ℝ)^k≤Real.exp (-c*L^(1/16:ℝ)) := by
      have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
      have hEq : 2*(1/4:ℝ)^k=Real.exp (Real.log 2-(k:ℝ)*(2*Real.log 2)) := by
        rw [Real.exp_sub,Real.exp_log (by norm_num),show (k:ℝ)*(2*Real.log 2)=(k:ℝ)*Real.log 4 by
          rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]; norm_num,
          Real.exp_nat_mul,Real.exp_log (by norm_num),div_pow,one_pow,mul_one_div]
      rw [hEq]
      apply Real.exp_le_exp.mpr
      change 4≤L^(1/16:ℝ) at hLarge
      dsimp only [c]
      have Hk : L^(1/16:ℝ)*Real.log 2≤(k:ℝ)*(2*Real.log 2) := by
        linarith only [mul_le_mul_of_nonneg_right hkL hl.le]
      have HL : 4*Real.log 2≤L^(1/16:ℝ)*Real.log 2 :=
        mul_le_mul_of_nonneg_right hLarge hl.le
      calc
        _ ≤ Real.log 2-L^(1/16:ℝ)*Real.log 2 := sub_le_sub_left Hk _
        _ = -(Real.log 2/2)*L^(1/16:ℝ)+(Real.log 2-L^(1/16:ℝ)*Real.log 2/2) := by ring
        _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          ((show Real.log 2*2≤4*Real.log 2 by linarith only [hl]).trans HL)))
    calc
      _ ≤ 2*(Q:ℝ)*(1*(1/4:ℝ)^k) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H₀ (by positivity : 0≤2*(Q:ℝ))
      _ = (Q:ℝ)*(2*(1/4:ℝ)^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H₁ (by positivity)
  refine ⟨E,?_,hBound,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hP,_⟩ := Finset.mem_filter.mp hx
    have h := Finset.mem_range.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hP⟩
  · intro q hq hqL hqU hqE A hA
    let x := q-(Q+1)
    have hx : x<Q := by dsimp [x]; omega
    have hqx : Q+1+x=q := by dsimp [x]; omega
    have hc' : prattEarlyIntermediateReciprocal S q≤2*v := by
      apply le_of_not_gt
      intro hbad
      have H : (Q+1+x).Prime ∧ 2*v<prattEarlyIntermediateReciprocal S (Q+1+x) := by
        rw [hqx]
        exact ⟨hq,hbad⟩
      exact hqE (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,H⟩,hqx⟩)
    have hqLog : L≤Real.log (q:ℝ) := Real.log_le_log hQ0 (by exact_mod_cast hqL.le)
    have hqLog2 : Real.log (q:ℝ)≤2*L := by
      have H' := Real.log_le_log (by exact_mod_cast hq.pos : (0:ℝ)<q)
        (by exact_mod_cast hqU : (q:ℝ)≤2*(Q:ℝ))
      rw [Real.log_mul (by norm_num) hQ0.ne'] at H'
      have H₁ : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      change Real.log (q:ℝ)≤Real.log 2+L at H'
      linarith only [H',H₁,hL1]
    have hSub : A⊆prattEarlyParallelGoodMultipliers S q := by
      intro m hm
      obtain ⟨hPm,hLo,hHi⟩ := hA m hm
      have hU' : L^2<(m:ℝ) := (pow_le_pow_left₀ hL0.le hqLog 2).trans_lt hLo
      have hm0 : (0:ℝ)<m := (sq_nonneg L).trans_lt hU'
      have hLm : Real.log (m:ℝ)≤2*L^(3/4:ℝ) := by
        refine hHi.trans ((Real.rpow_le_rpow (hL0.le.trans hqLog) hqLog2 (by norm_num)).trans ?_)
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL0.le]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
            (by norm_num : (3/4:ℝ)≤1))) (by positivity)
      have hMT : m≤T := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr ((Real.log_le_iff_le_exp hm0).mp hLm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by exact_mod_cast hm0,hMT⟩,hU'⟩,hPm⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)).trans hc').trans_eq
      (by dsimp [v]; ring)

#print axioms pratt_early_sparse_intermediate_from_moment
end
end Pratt
