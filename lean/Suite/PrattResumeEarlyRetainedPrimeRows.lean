import Suite.PrattResumeEarlyRetainedTrueDyad
import Suite.PrattResumeIteratesSeedPrimeUpper
import Suite.PrattResumeIteratesSeedSieveUniform
import Suite.PrattResumeEarlyFiniteRenewal

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def prattEarlyAffinePrimeRoots (Q a b : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun x=>(a*(Q+1+x)+b).Prime)

theorem pratt_early_affine_prime_roots_card (Q a b : ℕ) :
    (prattEarlyAffinePrimeRoots Q a b).card =
      ((Finset.Ioc Q (2*Q)).filter (fun m=>(a*m+b).Prime)).card := by
  let f := fun x=>Q+1+x
  have hEq : (prattEarlyAffinePrimeRoots Q a b).image f =
      ((Finset.Ioc Q (2*Q)).filter (fun m=>(a*m+b).Prime)) := by
    ext m
    simp only [prattEarlyAffinePrimeRoots,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
    constructor
    · rintro ⟨x,⟨hx,hP⟩,rfl⟩
      exact ⟨⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,hP⟩
    · rintro ⟨⟨hL,hU⟩,hP⟩
      let x := m-(Q+1)
      have hF : f x=m := by dsimp [f,x]; omega
      refine ⟨x,⟨by dsimp [x]; omega,?_⟩,hF⟩
      exact (show (a*f x+b).Prime by rw [hF]; exact hP)
  rw [←hEq]
  exact (Finset.card_image_of_injective _ (fun x y h=>by dsimp [f] at h; omega)).symm

private theorem pratt_early_retained_root_window
    (M x a b : ℕ) (hw : 1000000≤Real.log (M:ℝ)) (hx : x<M)
    (ha : 0<a) (hb : b≤1) (hA : Real.log (a:ℝ)≤
      3*(Real.log (M:ℝ))^(4/3:ℝ)-2*Real.log (M:ℝ)) :
    let w := Real.log (M:ℝ)
    w≤Real.log (a*(M+1+x)+b:ℕ) ∧ Real.log (a*(M+1+x)+b:ℕ)≤3*w^(4/3:ℝ) := by
  dsimp only
  let w := Real.log (M:ℝ)
  have hM1 : 1<(M:ℝ) := (Real.log_pos_iff (by positivity)).mp (by linarith only [hw])
  have hM0 := zero_lt_one.trans hM1
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hMnat : 3≤M := by
    by_contra H
    have hB := Real.log_le_log hM0 (by exact_mod_cast (show M≤2 by omega) : (M:ℝ)≤2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    linarith only [hB,h2,hw]
  have hComp : M≤a*(M+1+x)+b := by
    have H := Nat.mul_le_mul_right (M+1+x) (show 1≤a by omega)
    simp only [one_mul] at H
    omega
  refine ⟨Real.log_le_log hM0 (by exact_mod_cast hComp),?_⟩
  have hNat : a*(M+1+x)+b≤a*M^2 := by
    have hM' : M+1+x+1≤M^2 := by
      have hm := Nat.mul_le_mul_right M hMnat
      nlinarith only [hm,hx,hMnat]
    have H := Nat.mul_le_mul_left a hM'
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  have hR0 : (0:ℝ)<(a*(M+1+x)+b:ℕ) := by exact_mod_cast (show 0<a*(M+1+x)+b by positivity)
  have H := Real.log_le_log hR0 (by exact_mod_cast hNat :
    ((a*(M+1+x)+b:ℕ):ℝ)≤(a:ℝ)*(M:ℝ)^2)
  rw [Real.log_mul ha0.ne' (by positivity),Real.log_pow] at H
  push_cast at H ⊢
  linarith only [hA,H]

private theorem pratt_early_retained_start_reciprocal (M a b j : ℕ) (Good : ℕ→Prop)
    (hM : 0<M) (ha : 0<a) (I : Finset ℕ) (hI : I⊆prattEarlyAffinePrimeRoots M a b) :
    (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M a b j (Real.log (M:ℝ)) x,
        (a:ℝ)/(readPrimePath (a*(M+1+x)+b) u:ℝ))≤
    (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M a b j (Real.log (M:ℝ)) x,
        ((a*(M+1+x)+b:ℕ):ℝ)/(readPrimePath (a*(M+1+x)+b) u:ℝ))/(M:ℝ) := by
  simp only [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro u hu
  have hP := (Finset.mem_filter.mp hu).2
  have hxP := (Finset.mem_filter.mp (hI hx)).2
  have hPosNat : 0<readPrimePath (a*(M+1+x)+b) u := by
    simpa using (pratt_early_retained_word_prefix hP.1 hxP u.length le_rfl).2.pos
  have hPos : (0:ℝ)<readPrimePath (a*(M+1+x)+b) u := by exact_mod_cast hPosNat
  rw [div_div, mul_comm _ (M:ℝ), ←div_div]
  apply div_le_div_of_nonneg_right _ hPos.le
  apply (le_div_iff₀ (by exact_mod_cast hM : (0:ℝ)<M)).mpr
  exact_mod_cast (show a*M≤a*(M+1+x)+b from
    (Nat.mul_le_mul_left _ (by omega : M≤M+1+x)).trans (Nat.le_add_right _ _))

private theorem pratt_early_retained_row_normalize (M a b j : ℕ) (Good : ℕ→Prop)
    (hM : 0<M) (ha : 0<a) (I : Finset ℕ) (hI : I⊆prattEarlyAffinePrimeRoots M a b)
    (C : ℝ) (hCard : (I.card:ℝ)≤C*(M:ℝ)/Real.log (M:ℝ))
    (hRow : let w:=Real.log (M:ℝ)
      (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M a b j w x,
          ((a*(M+1+x)+b:ℕ):ℝ)/(readPrimePath (a*(M+1+x)+b) u:ℝ))≤
      ((I.card:ℝ)+2*(M:ℝ)*w^(-(1:ℝ)))*(w^(-(1/128000:ℝ)))^j) :
    let w:=Real.log (M:ℝ)
    (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M a b j w x,
        (a:ℝ)/(readPrimePath (a*(M+1+x)+b) u:ℝ))≤
    (C+2)*w^(-(1:ℝ))*(w^(-(1/128000:ℝ)))^j := by
  let w := Real.log (M:ℝ)
  dsimp only
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  refine (pratt_early_retained_start_reciprocal M a b j Good hM ha I hI).trans
    ((div_le_div_of_nonneg_right hRow hM0.le).trans ?_)
  have hU : 0≤(w^(-(1/128000:ℝ)))^j := by positivity
  have hN' : (I.card:ℝ)+2*(M:ℝ)*w^(-(1:ℝ))≤(M:ℝ)*((C+2)*w^(-(1:ℝ))) := by
    rw [Real.rpow_neg_one]
    exact (add_le_add_right hCard _).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN' hU) hM0.le).trans_eq (by
    field_simp [hM0.ne']; ring)

theorem pratt_early_retained_multiplier_dyad_row (Good : ℕ→Prop)
    (hGate : PrattEarlyIntermediateGate Good) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ M : ℕ in atTop,
      ∀ q j : ℕ, q.Prime → 0<j →
      let w := Real.log (M:ℝ)
      Real.log (q:ℝ)≤3*w^(4/3:ℝ)-2*w → (j:ℝ)≤w^(1/32:ℝ) →
      (∑ x∈prattEarlyAffinePrimeRoots M q 1,
        ∑ u∈prattEarlyRetainedFamily Good M q 1 j w x,
          (q:ℝ)/(readPrimePath (q*(M+1+x)+1) u:ℝ))≤
        C*w^(-(1:ℝ))*(w^(-(1/128000:ℝ)))^j := by
  obtain ⟨C,hC,hCount⟩ := pratt_seed_one_class_multiplier_uniform 1952 (by norm_num)
  refine ⟨C+2,by linarith,?_⟩
  filter_upwards [hCount,pratt_early_retained_affine_true_dyad Good hGate,
    pratt_early_retained_eventual_parameters] with M hCount hDyad hPar
  intro q j hq hj
  dsimp only
  intro hLog hl
  let w := Real.log (M:ℝ)
  let I := prattEarlyAffinePrimeRoots M q 1
  have hI : I⊆Finset.range M := Finset.filter_subset _ _
  obtain ⟨hM,hw,hE,hR,hDim⟩ := hPar
  have hw' : 1000000≤w := hw
  have hw1 : 1≤w := by linarith only [hw']
  have hw0 := zero_lt_one.trans_le hw1
  have hM0 : (0:ℝ)<M := (Real.exp_pos _).trans_le hM
  have hLarge : 3*w^(4/3:ℝ)≤w^2 := by
    have hU : w^(4/3:ℝ)≤w^(3/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
    have hV : 3≤w^(1/2:ℝ) := by
      rw [←Real.sqrt_eq_rpow]
      have hh := Real.sq_sqrt hw0.le
      nlinarith only [hh,hw',Real.sqrt_nonneg w]
    calc
      _ ≤ w^(1/2:ℝ)*w^(3/2:ℝ) :=
        mul_le_mul hV hU (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg hw0.le _)
      _ = _ := by rw [←Real.rpow_add hw0,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hAQ : (q:ℝ)≤Real.exp (w^2) := by
    rw [← Real.exp_log hq0]
    exact Real.exp_le_exp.mpr (hLog.trans (by linarith only [hLarge,hw0]))
  have hB : ((1+1:ℕ):ℝ)≤Real.exp (w^2) := by
    have hh := Real.add_one_le_exp (w^2)
    norm_num
    nlinarith only [hh,hw',sq_nonneg (w-1)]
  have hRow := hDyad q 1 j hq.pos hj hl hAQ hB I hI (fun x hx=>⟨
    (Finset.mem_filter.mp hx).2,pratt_early_retained_root_window M x q 1 hw
      (Finset.mem_range.mp (hI hx)) hq.pos (by decide) hLog⟩)
  have hN : (I.card:ℝ)≤C*(M:ℝ)/w := by
    rw [pratt_early_affine_prime_roots_card]
    exact hCount q hq.pos (fun p hp hd=>((Nat.dvd_prime hq).mp hd).resolve_left
      ((Finset.mem_filter.mp hp).2.ne_one))
  exact pratt_early_retained_row_normalize M q 1 j Good (by exact_mod_cast hM0) hq.pos I
    (fun _ h=>h) C hN hRow

theorem pratt_early_retained_prime_root_dyad_row (Good : ℕ→Prop)
    (hGate : PrattEarlyIntermediateGate Good) (σ : ℝ) (hσ : 0≤σ) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, 0<j →
      let w := Real.log (M:ℝ)
      (j:ℝ)≤w^(1/32:ℝ) →
      (∑ x∈prattEarlyAffinePrimeRoots M 1 0,
        ∑ u∈prattEarlyRetainedFamily Good M 1 0 j w x,
          prattEarlyWeight σ (readPrimePath (M+1+x) u))≤
        (Real.log 4+2)*(w^(-(1:ℝ))*w^(-σ))*(w^(-(1/128000:ℝ)))^j := by
  filter_upwards [pratt_early_retained_affine_true_dyad Good hGate,
    pratt_early_retained_eventual_parameters,eventually_ge_atTop (2:ℕ)] with M hDyad hPar hM2
  intro j hj
  dsimp only
  intro hl
  let w := Real.log (M:ℝ)
  let I := prattEarlyAffinePrimeRoots M 1 0
  have hI : I⊆Finset.range M := Finset.filter_subset _ _
  obtain ⟨hM,hw,hE,hR,hDim⟩ := hPar
  have hw' : 1000000≤w := hw
  have hw1 : 1≤w := by linarith only [hw']
  have hw0 := zero_lt_one.trans_le hw1
  have hRootLo : Real.log (1:ℕ)≤3*w^(4/3:ℝ)-2*w := by
    have H : w≤w^(4/3:ℝ) := by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hw1 (show (1:ℝ)≤4/3 by norm_num))
    simp only [Nat.cast_one,Real.log_one]
    linarith only [H,hw0]
  have hRoot (x : ℕ) (hx : x∈I) :
      (1*(M+1+x)+0).Prime ∧ w≤Real.log (1*(M+1+x)+0:ℕ) ∧
        Real.log (1*(M+1+x)+0:ℕ)≤3*w^(4/3:ℝ) :=
    ⟨(Finset.mem_filter.mp hx).2,pratt_early_retained_root_window M x 1 0 hw
      (Finset.mem_range.mp (hI hx)) (by decide) (by decide) hRootLo⟩
  have hA : (1:ℝ)≤Real.exp (w^2) := Real.one_le_exp (sq_nonneg _)
  have hRow := hDyad 1 0 j (by decide) hj hl (by simpa only [Nat.cast_one] using hA) (by simpa only [zero_add,Nat.cast_one] using hA) I hI hRoot
  have hN : (I.card:ℝ)≤Real.log 4*(M:ℝ)/w := by
    rw [pratt_early_affine_prime_roots_card]
    simpa only [one_mul,add_zero,mul_comm (Real.log 4)] using pratt_seed_prime_dyad_upper M hM2
  have hHalf := pratt_early_retained_row_normalize M 1 0 j Good (by omega) (by decide) I
    (fun _ h=>h) (Real.log 4) hN hRow
  have hPay : (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M 1 0 j w x,
      prattEarlyWeight σ (readPrimePath (M+1+x) u))≤
      (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M 1 0 j w x,
        (1:ℝ)/(readPrimePath (1*(M+1+x)+0) u:ℝ))*w^(-σ) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro u hu
    let q := 1*(M+1+x)+0
    have hP : PrattEarlyRetainedWord Good q (readPrimePath q u) u := (Finset.mem_filter.mp hu).2
    have hLen := ((pratt_early_run_words_in_mem _ _ _ _ _).mp (Finset.mem_filter.mp hu).1).1
    have hLenR : (u.length:ℝ)≤w^(1/32:ℝ) := by simpa only [hLen] using hl
    obtain ⟨hW,_⟩ := pratt_early_retained_word_geometry Good hP (hRoot x hx).1 w hw
      (hRoot x hx).2.1 (hRoot x hx).2.2 hLenR
    have hLog : w≤Real.log (readPrimePath q u:ℝ) := by simpa using (hW u.length le_rfl).1
    have hLog0 := hw0.trans_le hLog
    have hTilt := Real.rpow_le_rpow_of_nonpos hw0 hLog (neg_nonpos.mpr hσ)
    have hEq : q=M+1+x := by simp [q]
    simp only [one_mul,add_zero,←hEq]
    unfold prattEarlyWeight
    rw [one_div,mul_inv_rev,←Real.rpow_neg hLog0.le, mul_comm (Real.log (readPrimePath q u:ℝ)^(-σ)),←one_div]
    exact mul_le_mul_of_nonneg_left hTilt (by positivity)
  have hFinal := mul_le_mul_of_nonneg_right hHalf (by positivity : 0≤w^(-σ))
  simp only [Nat.cast_one] at hFinal
  refine hPay.trans (hFinal.trans_eq ?_)
  change (Real.log 4+2)*w^(-(1:ℝ))*(w^(-(1/128000:ℝ)))^j*w^(-σ) = _
  ring

#print axioms pratt_early_retained_multiplier_dyad_row
#print axioms pratt_early_retained_prime_root_dyad_row
end
end Pratt
