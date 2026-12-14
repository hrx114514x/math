import Suite.PrattV40QuantitativeFixedLongAboveCutoff
import Suite.PrattV40QuantitativeFixedLongAboveWeighted
import Suite.PrattV40QuantitativeFixedLongSmallExtension

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_all_positive_prime_word_gt_two
    (q : ℕ) (hq : 2<q) (w : List ℕ) (hM : ∀ m∈w,0<m)
    (hPrime : ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) :
    ∀ m∈w,2≤m := by
  induction w generalizing q with
  | nil => simp
  | cons m w ih =>
    have hm := hM m List.mem_cons_self
    have hqP : q.Prime := hPrime 0 (by simp)
    have hr : (m*q+1).Prime := hPrime 1 (by simp)
    have hInc : q<m*q+1 := by
      have H := Nat.mul_le_mul_right q (show 1≤m by omega)
      rw [Nat.one_mul] at H
      omega
    have hm2 : 2≤m := by
      by_contra! H
      have H1 : m=1 := by omega
      subst m
      rw [one_mul] at hr
      obtain ⟨i,hi⟩:=hqP.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩:=hr.odd_of_ne_two (by omega)
      omega
    have H := ih (m*q+1) (hq.trans hInc)
      (fun j hj=>hM j (List.mem_cons_of_mem _ hj))
      (fun i hi=>hPrime (i+1) (by simp only [List.length_cons]; omega))
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact hm2
    · exact H n hn

theorem source_fixed_weight_eq_real (s : ℝ) (w : List ℕ) :
    shiftWordWeight s w=ENNReal.ofReal (Pratt.prattFKLChainWeight s w) := by
  induction w with
  | nil => simp [shiftWordWeight,Pratt.prattFKLChainWeight]
  | cons m w ih =>
    change ENNReal.ofReal ((m:ℝ)^(-s))*shiftWordWeight s w =
      ENNReal.ofReal (((m:ℝ)^(-s))*Pratt.prattFKLChainWeight s w)
    rw [ih,ENNReal.ofReal_mul (by positivity)]

/-- The uniform fixed-bottom power exceptional path bound in source
§10, including the genuine small-prime first crossing. -/
theorem source_shift_uniform_long_power (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ,q.Prime→∀ Z : Finset (List ℕ),
        (∀ w∈Z,(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
          (Pratt.readPrimePath q w:ℝ)≤q*X ∧ a*Real.log X≤w.length) →
        (Z.card:ℝ)≤C*X^(1-δ) := by
  obtain ⟨c₃,γ,hc,hγ,Hmass⟩ := source_unrestricted_mass_actual
  have Hpar := source_fixed_saving_parameters a c₃ γ ha hc hγ
  have hev : ∀ᶠ T : ℕ in atTop, Real.exp 1 < (T:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop _)
  obtain ⟨T,⟨HM,HP⟩,hT⟩ := ((Hmass.and Hpar).and hev).exists
  let R := Real.log T
  let e := 4*Real.log R/R
  let s := 1+e
  let c := 1/(44*R^(1/4:ℝ))
  let δ := c*a/4
  let B := c₃*Real.exp (γ*(sourceLogStar T:ℝ))
  obtain ⟨hR,hGain,he⟩:=HP
  have hRstrict : 1<R := (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hT)).mpr hT
  have hLR : 0<Real.log R := Real.log_pos hRstrict
  have hR0 : 0<R := by linarith
  have hs : 1<s := by
    have he0 : 0<e := by dsimp [e]; positivity
    dsimp [s]
    linarith
  have hc0 : 0<c := by dsimp [c]; positivity
  have hδ0 : 0<δ := by dsimp [δ]; positivity
  let P := sourceCutoffPrimeSet T
  have hP : ∀ p∈P,p.Prime := fun p hp=>((sourceCutoffPrimeSet_exact T p).mp hp).1
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.prop⟩
  let K := 1+1/(s-1)
  let C := ((Fintype.card (Pratt.PrattFKLState P):ℝ)/(1-Real.exp (-c)))*K^(T+1)
  have hDen : 0<1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hK : 0<K := by
    have h := one_div_pos.mpr (show 0<s-1 by linarith)
    dsimp [K]
    linarith
  have hCard : 0<(Fintype.card (Pratt.PrattFKLState P):ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _=>1⟩)
  have hC : 0<C := mul_pos (div_pos hCard hDen) (pow_pos hK _)
  refine ⟨δ,C,hδ0,hC,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (2*((T:ℝ)+3)/a)),eventually_ge_atTop (1:ℝ)] with X hXbig hX
  intro q hq Z hZ
  have hX0 : 0<X := by linarith
  have hXL : 0≤Real.log X := Real.log_nonneg hX
  let J := Nat.ceil ((a/2)*Real.log X)
  have hL := (Real.le_log_iff_exp_le hX0).mpr hXbig
  have hL2 : (T:ℝ)+3≤(a/2)*Real.log X := by
    have H := mul_le_mul_of_nonneg_left hL (by positivity : 0≤a/2)
    have e : a/2*(2*((T:ℝ)+3)/a)=(T:ℝ)+3 := by field_simp <;> ring
    rwa [e] at H
  have hJt : T≤J := by
    have H := Nat.le_ceil ((a/2)*Real.log X)
    exact_mod_cast (show (T:ℝ)≤J by dsimp [J]; linarith)
  have hJplus (w : List ℕ) (hw : w∈Z) : J+(T+1)≤w.length := by
    have H₁ := Nat.ceil_lt_add_one (show 0≤(a/2)*Real.log X by positivity)
    have H₂ := (hZ w hw).2.2.2
    exact_mod_cast (show (J:ℝ)+((T:ℝ)+1)≤(w.length:ℝ) by dsimp [J]; linarith)
  have hWprod (w : List ℕ) (hw : w∈Z) : (w.prod:ℝ)≤X := by
    have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
    have HH : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by
      exact_mod_cast source_readPrimePath_mul_prod_le q w
    exact le_of_mul_le_mul_left (HH.trans (hZ w hw).2.2.1) hq0
  let U := (Fintype.card (Pratt.PrattFKLState P):ℝ)*Real.exp (-c*J)/(1-Real.exp (-c))
  have hU : 0≤U := by dsimp [U]; positivity
  have hT2 : 2≤T := by
    have H : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact_mod_cast (H.trans hT.le)
  have hLarge (p : ℕ) (hp : p.Prime) (hpT : T<p) (E : Finset (List ℕ))
      (hE : ∀ w∈E,J≤w.length ∧ (∀ m∈w,0<m) ∧ (w.prod:ℝ)≤X ∧
        ∀ i≤w.length,(Pratt.readPrimePath p (w.take i)).Prime) :
      (∑ w∈E,Pratt.prattFKLChainWeight s w)≤U := by
    let S := E.biUnion (fun w=>w.toFinset)
    have hS (m : ℕ) (hm : m∈S) : 2≤m := by
      obtain ⟨w,hw,hm⟩:=Finset.mem_biUnion.mp hm
      exact source_all_positive_prime_word_gt_two p (lt_of_le_of_lt hT2 hpT) w
        (hE w hw).2.1 (hE w hw).2.2.2 m (List.mem_toFinset.mp hm)
    have hRow (n : ℕ) (hn : J≤n) (b : Pratt.PrattFKLState P) :=
      HM P S hP (sourceCutoffPrimeSet_exact T) hS n (hJt.trans hn) b
    have hRow' (n : ℕ) (hn : J≤n) (b : Pratt.PrattFKLState P) :
        (∑ t : ShiftHistory P S hP n b,
          if sourceFullWordLog (shiftHistoryWord hP n b t)≤B*n
          then shiftWordWeight s (shiftHistoryWord hP n b t) else 0)≤
          ENNReal.ofReal (Real.exp (-c*n)) := by
      convert hRow n hn b using 3 <;> dsimp [R,c,e,s,B] <;> ring
    have hE' (w : List ℕ) (hw : w∈E) : J≤w.length ∧ (∀ m∈w,m∈S) ∧
        (∀ i≤w.length,(Pratt.readPrimePath p (w.take i)).Prime) ∧ sourceFullWordLog w≤B*(w.length:ℝ) := by
      obtain ⟨hJ,hM,hWP,hPfx⟩:=hE w hw
      refine ⟨hJ,fun m hm=>Finset.mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr hm⟩,hPfx,?_⟩
      have hWpositive := source_nat_prod_pos w hM
      rw [sourceFullWordLog_eq_prod w hM]
      refine (Real.log_le_log (by exact_mod_cast hWpositive) hWP).trans ?_
      have hJ₀ := (Nat.le_ceil ((a/2)*Real.log X)).trans (show (J:ℝ)≤w.length by exact_mod_cast hJ)
      have hG₀ : 2/a≤B := hGain
      have hprod : 2/a*(a/2*Real.log X)=Real.log X := by field_simp <;> ring
      exact ((hprod ▸ mul_le_mul_of_nonneg_left hJ₀ (by positivity : 0≤2/a))).trans
        (mul_le_mul_of_nonneg_right hG₀ (Nat.cast_nonneg _))
    have H := source_fixed_above_cutoff_weight_tail T P S hP (sourceCutoffPrimeSet_exact T) p J hpT
      s c B hc0 hS E hE' hRow'
    simp_rw [source_fixed_weight_eq_real] at H
    have hNN (w : List ℕ) (_ : w∈E) : 0≤Pratt.prattFKLChainWeight s w :=
      Pratt.fkl_word_weight_nonneg _ (fun _=>by positivity) w
    rw [←ENNReal.ofReal_sum_of_nonneg hNN] at H
    exact (ENNReal.ofReal_le_ofReal_iff hU).mp H
  have H := source_fixed_small_start_long_extension T J s X U hs hU hLarge q hq Z (fun w hw=>
    ⟨hJplus w hw,(hZ w hw).1,hWprod w hw,(hZ w hw).2.1⟩)
  have hMain : (Z.card:ℝ)≤X^s*(U*K^(T+1)) := by
    have hSingle (w : List ℕ) (hw : w∈Z) : 1≤X^s*Pratt.prattFKLChainWeight s w := by
      have HW : Pratt.prattFKLChainWeight s w = (w.prod:ℝ)^(-s) := by
        have h := (source_fixed_weight_eq_real s w).symm.trans (source_shiftWordWeight_eq_prod s w)
        have h' := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_ofReal (show 0≤Pratt.prattFKLChainWeight s w from
          Pratt.fkl_word_weight_nonneg _ (fun _=>by positivity) w),ENNReal.toReal_ofReal (by positivity)] at h'
        exact h'
      have hP0 : (0:ℝ)<w.prod := by exact_mod_cast source_nat_prod_pos w (hZ w hw).1
      rw [HW,Real.rpow_neg hP0.le,←div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hP0 _)).mpr (Real.rpow_le_rpow hP0.le (hWprod w hw) (by linarith))
    calc
      _ = ∑ _ ∈ Z,(1:ℝ) := by simp
      _ ≤ ∑ w∈Z,X^s*Pratt.prattFKLChainWeight s w := Finset.sum_le_sum hSingle
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left H (by positivity)
  refine hMain.trans ?_
  have hF : Real.exp (-c*(J:ℝ))≤Real.exp (-c*(a/2)*Real.log X) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a/2)*Real.log X)) hc0.le
    linarith
  have hMul : X^s*Real.exp (-c*(a/2)*Real.log X)≤X^(1-δ) := by
    rw [mul_comm (-c*(a/2)),←Real.rpow_def_of_pos hX0,←Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by
      have ht : a/(176*R^(1/4:ℝ))=δ := by dsimp [δ,c]; ring
      rw [ht] at he
      change e≤δ at he
      dsimp [s,δ] at he ⊢
      linarith)
  have hProd := mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hX0.le s)
  convert mul_le_mul_of_nonneg_left (hProd.trans hMul) hC.le using 1 <;> dsimp [C,U] <;> ring

#print axioms source_shift_uniform_long_power
end
end QuantitativePratt
