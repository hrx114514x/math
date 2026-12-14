import Suite.PrattV40QuantitativeSourceTypicalUpperBudget
import Suite.PrattV40QuantitativeSourceTypicalMiddleRecipient
import Suite.PrattV40QuantitativeSourceTypicalThresholdRounding
import Suite.PrattV40QuantitativeSourceMiddleExceptionAsymptotic
import Suite.PrattV40QuantitativeSourceMiddleLabelMonotone
import Suite.PrattV40QuantitativeSourceFullHeightTopCover

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceTypicalPrimeExceptions (M : ℕ) (K γ : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  let R := Real.log T
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  (Finset.Icc 2 M).filter (fun p=>p.Prime ∧ K*T*R/G<(Pratt.height p:ℝ))

/-- Source main quantitative height endpoint, including the reciprocal
exception mass needed for the integer iteration consequence. -/
theorem source_quantitative_prime_height_typical :
    ∃ γ : ℝ,0<γ ∧ ∀ D : ℝ,0<D→∃ K : ℝ,0<K ∧ ∀ᶠ M : ℕ in atTop,
      (((sourceTypicalPrimeExceptions M K γ).card:ℝ)≤
        (M:ℝ)*(99/(Real.log (M:ℝ))^D)) ∧
      (∑ p∈sourceTypicalPrimeExceptions M K γ,1/(p:ℝ))≤99/(Real.log (M:ℝ))^D := by
  obtain ⟨c₃,γ,hc,hγ,Hmid⟩:=source_middle_exception_eventual
  refine ⟨γ,hγ,?_⟩
  intro D hD
  obtain ⟨σ,t,δ,Q₀,_,ht,hδ,hQ,Hrows⟩ := Pratt.pratt_manuscript_good_path_rows
  obtain ⟨A,hA,hParam1,hParam2⟩ := Pratt.pratt_source_choose_cutoff_constant σ D (δ/2) t
    hD (by positivity) ht
  let K := (4*A+1)*Real.exp γ/c₃+A+5
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hT := Real.tendsto_log_atTop.comp hL
  let D' := 2*(D+(σ:ℝ)+2)
  have hD' : 0<D' := by dsimp [D']; positivity
  have hMid := ((tendsto_nat_floor_atTop (α:=ℝ)).comp hT).eventually (Hmid (4*A) D' (by linarith) hD')
  have hTh := hT.eventually (source_typical_floor_thresholds A c₃ γ hA hc hγ)
  filter_upwards [Pratt.pratt_eventual_growth_inputs A hA Q₀,hMid,hTh] with M H Hmid' Hth
  dsimp only [Function.comp_apply] at *
  obtain ⟨hM,hL,hT4,hTL,hGrow,hYC⟩:=H
  let L := Real.log (M:ℝ)
  let T := Real.log L
  let N := ⌊T⌋₊
  let R := Real.log T
  let G₀ := Real.exp (γ*(sourceLogStar T:ℝ))
  let Y := Pratt.prattSourceCutoff A T
  let Y' := Pratt.prattSourceCutoff (4*A) N
  let J := Pratt.prattSourceDepth A T
  let h := Nat.ceil ((4*A+1)*(N:ℝ)*Real.log N/(c₃*Real.exp (γ*(sourceLogStar N:ℝ))))
  obtain ⟨hN4,hYY,hBound⟩:=Hth
  obtain ⟨E,hE,hRows⟩:=Hrows M
  let Good := Pratt.prattCanonicalGood M Q₀ E
  let LowBad := Pratt.prattRealExceptionalRoots Y M Q₀ E
  let Upper := Pratt.prattExceptionalTop M LowBad Good ∪ Pratt.prattDeepGoodTop Y J M Good
  let Mid := sourceMiddleLastLabels N Y' h
  let MidTop := Pratt.prattExceptionalTop M Mid Good
  let F := sourceTypicalPrimeExceptions M K γ
  have hGood (p : ℕ) (hp : Good p) : p.Prime ∧ p≤M := ⟨hp.1,hp.2.1⟩
  have hExc (p : ℕ) (hpY : Y≤p) (hpM : p≤M) (hp : p.Prime) (hb : ¬Good p) : p∈LowBad :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpY,hpM⟩,hp,hb⟩
  have hY := (Pratt.pratt_source_cutoff_bounds A T hA hT4 hTL).1
  have hF (p : ℕ) (hp : p∈F) : 2≤p ∧ p≤M := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  have hSub : F⊆Upper∪MidTop := by
    intro p hp
    obtain ⟨hv,hP,hGt⟩:=Finset.mem_filter.mp hp
    have hHard : Nat.log 2 N+h+J+2<Pratt.height p := by
      exact_mod_cast hBound.trans_lt hGt
    have hN2 : 2≤N := (by decide : 2≤4).trans hN4
    have H := source_full_height_top_cover N Y h J M p hN2 (by omega) hP (Finset.mem_Icc.mp hv).2
      LowBad Good hGood hExc hHard
    rcases Finset.mem_union.mp H with H|H
    · exact Finset.mem_union_left _ H
    · exact Finset.mem_union_right _ (source_prattExceptionalTop_mono M Good
        (source_middle_last_labels_monotone N h hYY) H)
  have hSub' : F⊆(Upper.filter (fun p=>2≤p ∧ p≤M))∪(MidTop.filter (fun p=>2≤p ∧ p≤M)) := by
    intro p hp
    rcases Finset.mem_union.mp (hSub hp) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hF p hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hF p hp⟩)
  have Hup := source_typical_upper_reciprocal_mass σ M Q₀ t δ A D E ht hδ (by omega) hL hA hD
    T rfl hT4 hTL hGrow hYC hParam1 hParam2 hE (hRows Pratt.prattCanonicalDyad)
  have HM := source_middle_recipient_reciprocal σ M (by omega) hL t ht.le Mid
    (fun p hp=>(lt_of_le_of_lt hN4 (source_middle_last_labels_large N Y' h p hp).2.1).le)
    Good hGood (hRows Pratt.prattCanonicalDyad)
  have hnT := (source_floor_scale_bounds T hT4).1
  have hMidTail : Real.exp (-D'*(N:ℝ))≤L^(-(D+(σ:ℝ)+2)) := by
    rw [Real.rpow_def_of_pos (show 0<L by linarith)]
    apply Real.exp_le_exp.mpr
    dsimp [D',T]
    dsimp [T] at hnT
    nlinarith [mul_le_mul_of_nonneg_left hnT (show 0≤2*(D+(σ:ℝ)+2) by positivity)]
  have hRecMiddle : (∑ p∈MidTop.filter (fun p=>2≤p ∧ p≤M),1/(p:ℝ))≤5/L^D := by
    refine HM.trans ((mul_le_mul_of_nonneg_left (Hmid'.trans hMidTail) (by positivity)).trans_eq ?_)
    have hL0 : 0<L := by linarith
    rw [←Real.rpow_natCast,show ((σ+2:ℕ):ℝ)=(σ:ℝ)+2 by push_cast; ring]
    rw [mul_assoc,←Real.rpow_add hL0,show ((σ:ℝ)+2)+-(D+(σ:ℝ)+2)=-D by ring,
      Real.rpow_neg hL0.le,div_eq_mul_inv]
  have hRec : (∑ p∈F,1/(p:ℝ))≤99/L^D := by
    have hN (p : ℕ) : 0≤1/(p:ℝ) := by positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSub' (fun p _ _=>hN p)).trans ?_
    have hU : (∑ p∈(Upper.filter (fun p=>2≤p ∧ p≤M))∪(MidTop.filter (fun p=>2≤p ∧ p≤M)),1/(p:ℝ))≤
      (∑ p∈Upper.filter (fun p=>2≤p ∧ p≤M),1/(p:ℝ)) +
        (∑ p∈MidTop.filter (fun p=>2≤p ∧ p≤M),1/(p:ℝ)) := by
      let U := Upper.filter (fun p=>2≤p ∧ p≤M)
      let V := MidTop.filter (fun p=>2≤p ∧ p≤M)
      have H : (∑ p∈U∪V,1/(p:ℝ))+(∑ p∈U∩V,1/(p:ℝ)) =
          (∑ p∈U,1/(p:ℝ))+(∑ p∈V,1/(p:ℝ)) := Finset.sum_union_inter
      have H' : 0≤∑ p∈U∩V,1/(p:ℝ) := Finset.sum_nonneg (fun p _=>hN p)
      change (∑ p∈U∪V,1/(p:ℝ)) ≤ (∑ p∈U,1/(p:ℝ))+(∑ p∈V,1/(p:ℝ))
      linarith
    exact hU.trans ((add_le_add Hup hRecMiddle).trans_eq (by ring))
  refine ⟨?_,hRec⟩
  change (F.card:ℝ)≤_
  calc
    _ = ∑ _∈F,(1:ℝ) := by simp
    _ ≤ ∑ p∈F,(M:ℝ)*(1/(p:ℝ)) := Finset.sum_le_sum (fun p hp=>by
      have H := hF p hp
      rw [mul_one_div]
      exact (one_le_div (show (0:ℝ)<p by exact_mod_cast (show 0<p by omega))).mpr (by exact_mod_cast H.2))
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hRec (Nat.cast_nonneg _)

#print axioms source_quantitative_prime_height_typical
end
end QuantitativePratt
