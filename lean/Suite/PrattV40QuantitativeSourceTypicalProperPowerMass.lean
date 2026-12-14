import Suite.PrattV40QuantitativeSourceTypicalParentTopCover
import Suite.PrattV40QuantitativeSourceRawMiddleOverhead
import Suite.PrattV40QuantitativeSourceTypicalUpperBudget
import Suite.PrattV40QuantitativeSourceTypicalMiddleRecipient

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceTypicalPowerBase (M : ℕ) (γ : ℝ) : ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  let R := Real.log T
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  Nat.floor (Real.exp (T*R/G/4))

set_option maxHeartbeats 5000000 in
theorem source_typical_excessive_power_top_mass (γ D : ℝ) (hγ : 0<γ) (hD : 0<D) :
    ∀ᶠ M : ℕ in atTop,
      let Y₀ := sourceTypicalPowerBase M γ
      let W := Y₀^2
      let L := Real.log (M:ℝ)
      let T := Real.log L
      let R := Real.log T
      let G₀ := Real.exp (γ*(sourceLogStar T:ℝ))
      ((sourcePowerBadInitial W M).card:ℝ)≤(M:ℝ)*(6/L^D) ∧
      (Nat.log 2 W:ℝ)≤T*R/G₀ ∧
      ∃ E : Finset ℕ,
        (∀ p∈E,2≤p ∧ p≤M) ∧
        ((∑ p∈E,1/(p:ℝ))≤214/L^D) ∧
        (∀ p q,p.Prime→p≤M→q∈sourcePowerBadParent W M→
          Relation.ReflTransGen sourcePrimeChild p q→p∈E) := by
  obtain ⟨σ,t,δ,Q₀,_,ht,hδ,hQ,Hrows⟩:=Pratt.pratt_manuscript_good_path_rows
  obtain ⟨A,hA,hParam1,hParam2⟩:=Pratt.pratt_source_choose_cutoff_constant σ D (δ/2) t
    hD (by positivity) ht
  let K := 20*(A+1)+6
  let D' := D+(σ:ℝ)+3
  have hK : 0<K := by dsimp [K]; positivity
  have hD' : 0<D' := by dsimp [D']; positivity
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [Pratt.pratt_eventual_growth_inputs A hA Q₀,
    hT.eventually (source_typical_power_cutoff_sizes γ hγ),
    hT.eventually (source_raw_middle_overhead A hA),
    hT.eventually (source_middle_saving_dominates γ (1/4) K D' hγ (by norm_num) hK hD')]
    with M H Hpower Hraw Hdom
  simp only [Function.comp_apply] at H Hpower Hraw Hdom
  let L := Real.log (M:ℝ)
  let T := Real.log L
  let R := Real.log T
  let G₀ := Real.exp (γ*(sourceLogStar T:ℝ))
  let Y₀ := sourceTypicalPowerBase M γ
  let W := Y₀^2
  obtain ⟨hM,hL,hT4,hTL,hGrow,hYC⟩:=H
  let N := ⌊T⌋₊
  let S := T*R/G₀
  let Y := Pratt.prattSourceCutoff A T
  let J := Pratt.prattSourceDepth A T
  let e := 4*Real.log (Real.log N)/Real.log N
  let c := (56/5:ℝ)*Real.exp (-e*Real.log N)/(Real.log N*e)
  obtain ⟨hY₀,hW,hWlog,hYrec⟩:=Hpower
  obtain ⟨hN,hY,he,he1,hRaw⟩:=Hraw
  have hL0 : 0<L := by dsimp [L]; linarith
  have hR : 1≤R := hTL
  have hT0 : 0<T := by dsimp [T,L]; linarith
  have hSdom : K*T*Real.log R + D'*T ≤ S/4 := by
    have hPow : R^(3/4:ℝ)≤R := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (3/4:ℝ)≤1)
    calc
      _ ≤ (1/4:ℝ)*T*R^(3/4:ℝ)/G₀ := Hdom
      _ ≤ (1/4:ℝ)*T*R/G₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (Real.exp_nonneg _)
      _ = _ := by dsimp [S]; ring
  have hKpos : 0≤K*T*Real.log R := by
    exact mul_nonneg (mul_nonneg hK.le hT0.le) (Real.log_nonneg hR)
  have hDT : D*T≤S/4 := by dsimp [D'] at *; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) σ) hT0.le]
  have hExp : Real.exp (K*T*Real.log R)*Real.exp (-S/4)≤L^(-D') := by
    rw [←Real.exp_add,Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    change K*T*Real.log R + -S/4≤Real.log L * -D'
    have ht : Real.log L=T := rfl
    rw [ht]
    linarith
  have hInitial : ((sourcePowerBadInitial W M).card:ℝ)≤(M:ℝ)*(6/L^D) := by
    have hPow : Real.exp (-S/4) ≤ L^(-D) := by
      rw [Real.rpow_def_of_pos hL0]
      apply Real.exp_le_exp.mpr
      change -S/4≤T*(-D)
      linarith
    have h0 := source_excessive_power_initial_mass Y₀ M hY₀
    have h1 := hYrec.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
    exact h0.trans ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (by rw [Real.rpow_neg hL0.le,div_eq_mul_inv]))
  refine ⟨hInitial,hWlog,?_⟩
  obtain ⟨E,hE,hRows⟩:=Hrows M
  let Good := Pratt.prattCanonicalGood M Q₀ E
  let LowBad := Pratt.prattRealExceptionalRoots Y M Q₀ E
  let Upper := Pratt.prattExceptionalTop M LowBad Good
  let UpperGood := Pratt.prattDeepGoodTop Y J M Good
  let Parents := sourcePowerBadParent W M
  let Q := Parents.filter (fun r=>N<r ∧ r≤Y)
  let Red := sourceRawMiddleRecipients Q Y
  let MidTop := Pratt.prattExceptionalTop M (Parents∪Red) Good
  let U := Upper.filter (fun p=>2≤p ∧ p≤M)
  let V := MidTop.filter (fun p=>2≤p ∧ p≤M)
  have hGood (p : ℕ) (hp : Good p) : p.Prime ∧ p≤M := ⟨hp.1,hp.2.1⟩
  have hExc (p : ℕ) (hpY : Y≤p) (hpM : p≤M) (hp : p.Prime) (hb : ¬Good p) : p∈LowBad :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpY,hpM⟩,hp,hb⟩
  have hY4 := (Pratt.pratt_source_cutoff_bounds A T hA hT4 hTL).1
  have hSubP (q : ℕ) (hq : q∈Parents) : N<q :=
    hW.trans_lt (source_power_parent_gt_threshold W M q hq)
  have hPar := source_excessive_power_parent_mass Y₀ M hY₀ (by omega : 0<M)
  have hPar' : (∑ q∈Parents,1/(q:ℝ))≤(12*L)*Real.exp (-S/4) := by
    have H := hPar.trans (mul_le_mul_of_nonneg_left hYrec (by positivity : 0≤1+L))
    have H' := mul_le_mul_of_nonneg_right (show (1+L)*6≤12*L by dsimp [L]; linarith) (Real.exp_nonneg (-S/4))
    exact H.trans ((by ring : (1+L)*(6*Real.exp (-S/4))=((1+L)*6)*Real.exp (-S/4)).le.trans H')
  have hQ : (∑ q∈Q,1/(q:ℝ))≤(12*L)*Real.exp (-S/4) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)).trans hPar'
  have Hred := source_raw_middle_recipient_mass N Y hN hY Q (fun q hq=>(Finset.mem_filter.mp hq).2) e he he1
  have hRed : (∑ q∈Red,1/(q:ℝ))≤(12*L)*L^(-D') := by
    have H := mul_le_mul hRaw hQ (by positivity) (Real.exp_nonneg _)
    have H' : (∑ q∈Red,1/(q:ℝ))≤Real.exp (K*T*Real.log R)*(12*L*Real.exp (-S/4)) := Hred.trans H
    exact H'.trans ((by ring : Real.exp (K*T*Real.log R)*(12*L*Real.exp (-S/4))=
      12*L*(Real.exp (K*T*Real.log R)*Real.exp (-S/4))).le.trans
        (mul_le_mul_of_nonneg_left hExp (by positivity)))
  have hPar'' : (∑ q∈Parents,1/(q:ℝ))≤(12*L)*L^(-D') := by
    refine hPar'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (show Real.exp (-S/4)≤Real.exp (K*T*Real.log R)*Real.exp (-S/4) from ?_).trans hExp
    simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hKpos) (Real.exp_nonneg (-S/4))
  have hW4 : 4≤W := by dsimp [W]; exact pow_le_pow_left' (show 2≤Y₀ from hY₀) 2
  have hRoot (r : ℕ) (hr : r∈Parents∪Red) : 4≤r := by
    rcases Finset.mem_union.mp hr with hr|hr
    · have hh := hSubP r hr
      exact hW4.trans (source_power_parent_gt_threshold W M r hr).le
    · obtain ⟨n,hn,hr⟩:=Finset.mem_biUnion.mp hr
      obtain ⟨q,hq,hr⟩:=Finset.mem_biUnion.mp hr
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hr
      have hqP := (Finset.mem_filter.mp ((Finset.mem_filter.mp hq).1)).2.1
      have hMr := (Finset.mem_filter.mp hw).2.2.1
      have hh := source_route_label_above_start q w (fun m hm=>(Finset.mem_Icc.mp (hMr m hm)).1) w.length le_rfl
      rw [List.take_length] at hh
      have hQ4 : 4≤q := hW4.trans (source_power_parent_gt_threshold W M q (Finset.mem_filter.mp hq).1).le
      exact hQ4.trans hh
  have hMidMass := source_middle_recipient_reciprocal σ M (by omega) hL t ht.le (Parents∪Red)
    hRoot Good hGood (hRows Pratt.prattCanonicalDyad)
  have hParRed : (∑ p∈Parents∪Red,1/(p:ℝ))≤(24*L)*L^(-D') := by
    have H : (∑ p∈Parents∪Red,1/(p:ℝ))+(∑ p∈Parents∩Red,1/(p:ℝ))=
        (∑ p∈Parents,1/(p:ℝ))+(∑ p∈Red,1/(p:ℝ)) := Finset.sum_union_inter
    have hPos : 0≤∑ p∈Parents∩Red,1/(p:ℝ) := Finset.sum_nonneg (fun _ _=>by positivity)
    linarith
  have hV : (∑ p∈V,1/(p:ℝ))≤120/L^D := by
    refine hMidMass.trans ((mul_le_mul_of_nonneg_left hParRed (by positivity)).trans_eq ?_)
    change 5*L^(σ+2)*(24*L*L^(-D'))=120/L^D
    have Hmul : L^(σ+2)*L = L^(((σ+2:ℕ):ℝ)+1) := by
      rw [Real.rpow_add hL0,Real.rpow_natCast,Real.rpow_one]
    rw [show 5*L^(σ+2)*(24*L*L^(-D'))=120*(L^(σ+2)*L*L^(-D')) by ring,
      Hmul,←Real.rpow_add hL0]
    have ePow : ((σ+2:ℕ):ℝ)+1+-D'=-D := by dsimp [D']; push_cast; ring
    rw [ePow,Real.rpow_neg hL0.le,div_eq_mul_inv]
  have hUpper := source_typical_upper_reciprocal_mass σ M Q₀ t δ A D E ht hδ (by omega) hL hA hD
    T rfl hT4 hTL hGrow hYC hParam1 hParam2 hE (hRows Pratt.prattCanonicalDyad)
  have hU : (∑ p∈U,1/(p:ℝ))≤94/L^D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_union_left)) (fun _ _ _=>by positivity)).trans hUpper
  refine ⟨U∪V,?_,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  · have H : (∑ p∈U∪V,1/(p:ℝ))+(∑ p∈U∩V,1/(p:ℝ)) =
        (∑ p∈U,1/(p:ℝ))+(∑ p∈V,1/(p:ℝ)) := Finset.sum_union_inter
    have hPos : 0≤∑ p∈U∩V,1/(p:ℝ) := Finset.sum_nonneg (fun _ _=>by positivity)
    calc
      _ ≤ (∑ p∈U,1/(p:ℝ))+(∑ p∈V,1/(p:ℝ)) := by linarith
      _ ≤ 94/L^D+120/L^D := add_le_add hU hV
      _ = _ := by ring
  · intro p q hp hpM hq hR
    have HH := source_typical_proper_parent_top_cover W N Y M p q hN (by omega) hp hpM
      (hSubP q hq) hq hR LowBad Good hGood hExc
    rcases Finset.mem_union.mp HH with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hp.two_le,hpM⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hp.two_le,hpM⟩)

#print axioms source_typical_excessive_power_top_mass
end
end QuantitativePratt
