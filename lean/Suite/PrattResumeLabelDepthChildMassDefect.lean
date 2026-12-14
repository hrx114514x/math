import Suite.PrattResumeLabelDepthMarkedRootRecursion
import Suite.PrattResumeLabelDepthPrimeNormReplace
import Suite.PrattResumeLabelRepeatedPrimeSquare
import Suite.PrattResumeLabelCoordinateMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_labels_depth_child_mass_defect_l1 (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>
      (∑ p∈prattLabelExpPrimeCut u,
        |(1-(∑ q∈children p,prattLabelChildMass u q))*Real.log u|)/
          ((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,HC⟩ := pratt_repeated_prime_log_square_bound
  have hL := pratt_label_depth_actual_normalization_replace H 1 (by norm_num)
  have hLog := (isLittleO_log_rpow_atTop (r:=1/8) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  let K := 9+Real.sqrt (6*C)
  have hD : Tendsto (fun u : ℝ=>K*u^(-(3/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall fun _=>by positivity) ?_
  filter_upwards [hL,hLog,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u HLu hlog hN hu
  let P := prattLabelExpPrimeCut u
  let N := (P.card:ℝ)
  let T := Real.log u
  let r (p : ℕ) := prattRepeatedPrimeLog (p-1)
  let f (p : ℕ) := 1-Real.log (p:ℝ)/u
  have hu₀ : 0<u := by linarith
  have hT : 0≤T := Real.log_nonneg hu
  have hN₀ : 0<N := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hNat : 0<P.card := by change 0<(P.card:ℝ) at hN₀; exact_mod_cast hN₀
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 0<Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤u := by
    obtain ⟨hm,hp'⟩:=Finset.mem_filter.mp hp
    have h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hm).2
    exact ⟨hp',Real.log_pos (by exact_mod_cast hp'.one_lt),
      (Real.log_le_log (by exact_mod_cast hp'.pos) h).trans_eq (Real.log_exp u)⟩
  have hQ : (∑ p∈P,f p)/N≤(2*T+6)/u := by
    have H₀ := HLu (fun p=>(Real.log (p:ℝ):ℂ)) (fun p hp=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)),one_mul])
    rw [one_mul] at H₀
    convert H₀ using 1
    apply congrArg (fun z : ℝ=>z/N)
    apply Finset.sum_congr rfl
    intro p hp
    have h := hP p hp
    unfold f
    rw [←Complex.ofReal_div,←Complex.ofReal_div,div_self h.2.1.ne',
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr ((div_le_iff₀ hu₀).mpr (by simpa only [one_mul] using h.2.2)))]
  have hR : (∑ p∈P,(r p)^2)≤N*(6*C*u) := by
    let X := ⌊Real.exp u⌋₊
    have hSub : P.image (fun p=>p-1) ⊆ Finset.Icc 1 X := by
      intro n hn
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
      have hp' := (hP p hp).1
      have hpX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_Icc.mpr ⟨by have h:=hp'.two_le; omega,(Nat.sub_le p 1).trans hpX⟩
    have hEq : (∑ p∈P,(r p)^2)=∑ n∈P.image (fun p=>p-1),(prattRepeatedPrimeLog n)^2 := by
      rw [Finset.sum_image]
      · intro a ha b hb hab
        have hA := (hP a ha).1.two_le
        have hB := (hP b hb).1.two_le
        omega
    rw [hEq]
    have H := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun n _ _=>sq_nonneg _)).trans (HC X)
    have hX := Nat.floor_le (Real.exp_pos u).le
    have hE : Real.exp u≤N*(6*u) := (div_le_iff₀ (by positivity : 0<6*u)).mp hN
    exact (H.trans (mul_le_mul_of_nonneg_left (hX.trans hE) hC)).trans_eq (by ring)
  have hRa : (∑ p∈P,|r p|)/N≤Real.sqrt (6*C*u) := by
    have hS : (∑ p∈P,∑ q∈({0}:Finset ℕ),(r p)^2)≤N*(6*C*u) := by simpa only [Finset.sum_singleton] using hR
    have H := pratt_label_coordinate_mean_abs P {0} (fun p _=>r p) (6*C*u) hNat hS
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul] using H
  have hPt (p : ℕ) (hp : p∈P) :
      |(1-(∑ q∈children p,prattLabelChildMass u q))*T|≤T*f p+(T/u)+(T/u)*|r p| := by
    have ⟨hp',hpL,hpU⟩:=hP p hp
    have hM := (pratt_label_depth_actual_child_subprobability p hp' u hu₀ hpU).2
    have hR' := pratt_repeated_prime_log_exact (p-1) (by have h := hp'.two_le; omega)
    have hp'₀ : 0<((p-1:ℕ):ℝ) := by exact_mod_cast (show 0<p-1 by have H:=hp'.two_le; omega)
    have hpE : Real.log (p:ℝ)-Real.log ((p-1:ℕ):ℝ)≤1 := by
      rw [←Real.log_div (by exact_mod_cast hp'.ne_zero) hp'₀.ne']
      have hpR : 0<(p:ℝ) := by exact_mod_cast hp'.pos
      refine (Real.log_le_sub_one_of_pos (div_pos hpR hp'₀)).trans ?_
      have h : (p:ℝ)/((p-1:ℕ):ℝ)≤2 := by
        apply (div_le_iff₀ hp'₀).mpr
        rw [Nat.cast_sub (by have H:=hp'.two_le; omega),Nat.cast_one]
        have H : (2:ℝ)≤p := by exact_mod_cast hp'.two_le
        linarith
      linarith
    have hM' : 0≤(1-(∑ q∈children p,prattLabelChildMass u q))*T := mul_nonneg (sub_nonneg.mpr hM) hT
    rw [abs_of_nonneg hM']
    unfold prattLabelChildMass
    rw [←Finset.sum_div]
    change Real.log ((p-1:ℕ):ℝ)=(∑ q∈children p,Real.log (q:ℝ))+r p at hR'
    calc
      _ = T*f p+(T/u)*(Real.log (p:ℝ)-Real.log ((p-1:ℕ):ℝ)+r p) := by
        rw [hR']
        unfold f
        ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (add_le_add hpE (le_abs_self (r p)))
          (div_nonneg hT hu₀.le)
        linarith
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hPt) hN₀.le).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    add_div,add_div,Finset.sum_const,nsmul_eq_mul]
  change T*(∑ p∈P,f p)/N+N*(T/u)/N+(T/u)*(∑ p∈P,|r p|)/N≤_
  rw [mul_div_cancel_left₀ _ hN₀.ne',mul_div_assoc,mul_div_assoc]
  refine (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hQ hT) _)
    (mul_le_mul_of_nonneg_left hRa (div_nonneg hT hu₀.le))).trans ?_
  have hTp : T≤u^(1/8:ℝ) := by
    simpa only [T,Real.norm_eq_abs,abs_of_nonneg hT,abs_of_nonneg (Real.rpow_nonneg hu₀.le _),one_mul] using hlog
  have hR' : Real.sqrt (6*C*u)=Real.sqrt (6*C)*u^(1/2:ℝ) := by rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow u]
  let v := u^(1/8:ℝ)
  have hv : 1≤v := Real.one_le_rpow hu (by norm_num)
  have hA : T*((2*T+6)/u)+T/u≤9*(v^2/u) := by
    have H := mul_le_mul hTp (show 2*T+6≤2*v+6 by linarith [hTp]) (by positivity) (le_trans zero_le_one hv)
    have H' := mul_nonneg (show 0≤v-1 by linarith) (show 0≤7*v by positivity)
    rw [show T*((2*T+6)/u)+T/u=(T*(2*T+6)+T)/u by ring,
      show 9*(v^2/u)=(9*v^2)/u by ring]
    apply div_le_div_of_nonneg_right _ hu₀.le
    nlinarith only [H,H',hTp]
  have hv₂ : v^2/u=u^(-(3/4:ℝ)) := by
    unfold v
    have HD : u^(1/4:ℝ)/u=u^(-(3/4:ℝ)) := by
      have H := Real.rpow_sub hu₀ (1/4) 1
      rw [Real.rpow_one] at H
      rw [←H]
      congr 1
      norm_num
    rw [show (u^(1/8:ℝ))^2=u^(1/4:ℝ) by
      rw [←Real.rpow_natCast (u^(1/8:ℝ)) 2,←Real.rpow_mul hu₀.le]
      congr 1; norm_num,HD]
  have hB : T/u*Real.sqrt (6*C*u)≤Real.sqrt (6*C)*u^(-(3/8:ℝ)) := by
    rw [hR']
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hTp hu₀.le) (by positivity)).trans_eq ?_
    have H : u^(1/8:ℝ)*u^(1/2:ℝ)/u=u^(-(3/8:ℝ)) := by
      have H₀ := Real.rpow_sub hu₀ (1/8+1/2) 1
      rw [Real.rpow_one,Real.rpow_add hu₀] at H₀
      rw [←H₀]
      congr 1
      norm_num
    convert congrArg (fun y : ℝ=>Real.sqrt (6*C)*y) H using 1 <;> ring
  refine (add_le_add hA hB).trans ?_
  rw [hv₂,show K=9+Real.sqrt (6*C) by rfl,add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by norm_num)) _

#print axioms pratt_labels_depth_child_mass_defect_l1
end
end Pratt
