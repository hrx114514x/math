import Suite.PrattResumeLabelLargeSparseWindowGlobal
import Suite.PrattResumeLabelRenewalBounds

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_large_profile_from_window (C Z u ε : ℝ) (hε : 0≤ε)
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (hG : ∀ p∈prattLabelExpPrimeCut u,p∉prattLabelLargeExc C Z u →
      |labelCost g p|≤ε*Real.log (p:ℝ)) :
    |prattLabelRenewalProfile (labelCost g) u|≤
      4*ε*Real.log 2+(2/Real.log 2)*(∑ q∈prattLabelLargeExc C Z u,prattLabelPrimeLogWeight q) := by
  let X := ⌊Real.exp u⌋₊
  let P := prattLabelExpPrimeCut u
  let E := prattLabelLargeExc C Z u
  let L := 2/Real.log 2
  have hE : E⊆P := Finset.filter_subset _ _
  have hL : 0<L := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLog (p : ℕ) (hp : p∈P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have hT : ∑ p∈P,Real.log (p:ℝ)≤4*(X:ℝ)*Real.log 2 := by
    by_cases hX : 0<X
    · exact pratt_label_theta_linear_bound P X hX (fun p hp=>
        ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
    · have HP : P=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro p hp
        have H := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        change 1≤p ∧ p≤X at H
        omega
      rw [HP,Finset.sum_empty]
      positivity
  have hTerm (p : ℕ) (hp : p∈P) :
      |labelCost g p|≤ε*Real.log (p:ℝ)+(if p∈E then L*Real.log (p:ℝ) else 0) := by
    by_cases h : p∈E
    · rw [if_pos h]
      exact (labelCost_abs_log_bound g p (Finset.mem_filter.mp hp).2 hg).trans
        (le_add_of_nonneg_left (mul_nonneg hε (hLog p hp)))
    · rw [if_neg h,add_zero]
      exact hG p hp h
  have H : (∑ p∈P,|labelCost g p|)≤ε*(4*(X:ℝ)*Real.log 2)+L*(∑ p∈E,Real.log (p:ℝ)) := by
    refine (Finset.sum_le_sum hTerm).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.mul_sum]
    have HE : P.filter (fun p=>p∈E)=E := by
      ext p
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hE h,h⟩⟩
    rw [HE]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hT hε) _
  have hW : Real.exp (-u)*(∑ p∈E,Real.log (p:ℝ))≤∑ p∈E,prattLabelPrimeLogWeight p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have HM := hE hp
    obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp HM
    have hp₀ : (0:ℝ)<p := by exact_mod_cast hpP.pos
    have HP : (p:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hpI).2
    have H : Real.exp (-u)≤1/(p:ℝ) := by
      rw [Real.exp_neg,←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hp₀ HP
    have K := mul_le_mul_of_nonneg_right H (hLog p HM)
    exact K.trans_eq (by unfold prattLabelPrimeLogWeight; ring)
  have hX : (X:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  have hX' : Real.exp (-u)*(X:ℝ)≤1 := by
    have H := mul_le_mul_of_nonneg_left hX (Real.exp_pos (-u)).le
    rwa [←Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  change |Real.exp (-u)*(∑ p∈P,labelCost g p)|≤_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans H) (Real.exp_pos _).le).trans ?_
  calc
    _ = (4*ε*Real.log 2)*(Real.exp (-u)*(X:ℝ))+
      L*(Real.exp (-u)*(∑ p∈E,Real.log (p:ℝ))) := by ring
    _ ≤ (4*ε*Real.log 2)*1+L*(∑ p∈E,prattLabelPrimeLogWeight p) :=
      add_le_add (mul_le_mul_of_nonneg_left hX' (by positivity : 0≤4*ε*Real.log 2))
        (mul_le_mul_of_nonneg_left hW hL.le)
    _ = _ := by rw [mul_one]

def prattLabelSparseCorrectionConstant : ℝ :=
  (16/Real.log 2)*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))

theorem pratt_label_renewal_correction_sparse (Z u : ℝ) (hZ : 0<Z)
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (hgz : ∀ q : ℕ,(q:ℝ)≤Real.exp Z→g q=0) :
    |prattLabelRenewalCorrection (labelCost g) u|≤
      prattLabelSparseCorrectionConstant*Real.exp (-Z/4) := by
  let P := prattLabelExpPrimeCut u
  let B := 2/Real.log 2
  have hB : 0<B := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let A (p : ℕ) := 1/(p:ℝ)^(3/2:ℝ)
  have hA : Summable A := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hA0 (p : ℕ) : 0≤A p := by unfold A; positivity
  have hT (p : ℕ) (hp : p∈P) :
      |labelCost g p/((p:ℝ)*((p:ℝ)-1))|≤(8*B*Real.exp (-Z/4))*A p := by
    have hpP := (Finset.mem_filter.mp hp).2
    let r := (p:ℝ)
    have h₂ : 2≤r := by unfold r; exact_mod_cast hpP.two_le
    have hr : 0<r := by linarith
    by_cases hpZ : r≤Real.exp Z
    · have H : labelCost g p=0 := by
        apply prattLabelCost_zero_below g (p+1) p (by omega)
        intro q hq
        exact hgz q ((by unfold r; exact_mod_cast (show q≤p by omega) : (q:ℝ)≤r).trans hpZ)
      rw [H,zero_div,abs_zero]
      exact mul_nonneg (by positivity) (hA0 p)
    have HL : Real.log r≤4*r^(1/4:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (1/4:ℝ))
      rw [Real.log_rpow hr] at H
      linarith
    have Hpow : r^(7/4:ℝ)=r^(3/2:ℝ)*r^(1/4:ℝ) := by
      rw [←Real.rpow_add hr]
      norm_num
    have HlogZ : Z≤Real.log r := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_of_not_ge hpZ)
    have HE : r^(-(1/4):ℝ)≤Real.exp (-Z/4) := by
      rw [Real.rpow_def_of_pos hr]
      exact Real.exp_le_exp.mpr (by linarith)
    change |labelCost g p/(r*(r-1))|≤_
    rw [abs_div,abs_of_pos (mul_pos hr (by linarith))]
    have HB := (labelCost_abs_log_bound g p hpP hg).trans (mul_le_mul_of_nonneg_left HL hB.le)
    calc
      _ ≤ (B*(4*r^(1/4:ℝ)))/(r*(r-1)) :=
        div_le_div_of_nonneg_right HB (mul_pos hr (by linarith)).le
      _ ≤ (B*(4*r^(1/4:ℝ)))/(r*(r/2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hr.le)
      _ = (8*B)*r^(-(1/4):ℝ)*(1/r^(3/2:ℝ)) := by
        rw [Real.rpow_neg hr.le]
        have HK : r^(3/2:ℝ)*r^(1/4:ℝ)*r^(1/4:ℝ)=r^2 := by
          rw [←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_natCast]
          norm_num
        have H₂ : r^(1/4:ℝ)≠0 := (Real.rpow_pos_of_pos hr _).ne'
        have H₃ : r^(3/2:ℝ)≠0 := (Real.rpow_pos_of_pos hr _).ne'
        field_simp [hr.ne',H₂,H₃]
        rw [pow_two] at HK
        calc
          _ = 8*B*(r^(3/2:ℝ)*r^(1/4:ℝ)*r^(1/4:ℝ)) := by ring
          _ = _ := by rw [HK]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HE (by positivity)) (hA0 p)
  change |∑ p∈P,labelCost g p/((p:ℝ)*((p:ℝ)-1))|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hT).trans ?_)
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hA.sum_le_tsum P (fun p _=>hA0 p)) (by positivity)).trans_eq
    (by unfold prattLabelSparseCorrectionConstant B A; ring)

#print axioms pratt_label_large_profile_from_window
#print axioms pratt_label_renewal_correction_sparse
end
end Pratt
