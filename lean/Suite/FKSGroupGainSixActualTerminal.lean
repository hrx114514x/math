import Suite.FKSGroupGainSixActualFlags
import Suite.FKSGroupGainSixDeficitMargin
import Suite.FKSGroupGainSmallStarFees

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.gain_mean_ordinary_le_base
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : 2  ≤  (ed e).card) :
    A.gainMeanOrdinary e ≤ componentBase (ed e).card := by
  have H (c : E → Option V) : gainRobustOrdinary ed (A.kept c) e ≤ componentBase (ed e).card := by
    unfold gainRobustOrdinary
    rw [linearSurcharge,star_card_surcharge ((by decide : 1 ≤ 2).trans he)]
    split
    · exact (by norm_num : (0:ℝ) ≤ 1/3).trans (componentBase_ge _ he)
    · exact le_rfl
  have Hc : (0:ℝ)<A.gainAllTieChoices.card := by exact_mod_cast A.gainAllTieChoices_nonempty.card_pos
  unfold TolerantSamplingDraw.gainMeanOrdinary
  apply (div_le_iff₀ Hc).mpr
  exact (Finset.sum_le_sum (fun c (_ : c∈A.gainAllTieChoices)=> H c)).trans_eq
    (by simp [nsmul_eq_mul,mul_comm])

theorem TolerantSamplingDraw.gain_weak_low_ordinary_saving
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : 2  ≤  (ed e).card)
    (h3 : (ed e).card ≤ 3) (hU : A.usable e) (hW : A.offset e ≤ ℓ*τ) :
    (1/12:ℝ) ≤ componentBase (ed e).card-A.gainMeanOrdinary e := by
  by_cases H : A.isStrict e
  · rw [A.gain_mean_ordinary_strict e H,sub_zero]
    exact (by norm_num : (1/12:ℝ) ≤ 1/3).trans (componentBase_ge _ he)
  have HT : A.isTied e := ⟨hU,le_of_not_gt (fun h=>H ⟨hU,h⟩),hW⟩
  have hExact := A.gain_tied_fee_exact e HT
  change A.gainMeanOrdinary e=_ at hExact
  let k := (ed e).card
  let j := (ed (A.shortest (A.pivot e))).card
  have hMem : e∈A.ties (A.pivot e) := Finset.mem_filter.mpr ⟨HT.1.1,rfl,HT⟩
  have hJK : (j:ℝ) ≤ k := by exact_mod_cast (A.shortest_spec _ _ hMem).2
  have Hfrac : (j:ℝ)/((j:ℝ)+1) ≤ (k:ℝ)/(k+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hJK]
  have HB : 0 ≤ componentBase k := (by norm_num : (0:ℝ) ≤ 1/3).trans (componentBase_ge _ he)
  rw [linearSurcharge,star_card_surcharge ((by decide : 1 ≤ 2).trans he)] at hExact
  change A.gainMeanOrdinary e=componentBase k*((j:ℝ)/(j+1)) at hExact
  have HFE := mul_le_mul_of_nonneg_left Hfrac HB
  have HA : componentBase k*((k:ℝ)/(k+1))=componentBase k-componentBase k/(k+1) := by
    field_simp
    <;> ring
  rw [HA] at HFE
  linarith only [HFE,hExact,gain_special_tied_saving k he h3]

theorem TolerantSamplingDraw.gain_side_ordinary_saving
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E)
    (hr : ∀ e∈U,2  ≤  (ed e).card) :
    0 ≤ (∑ e∈U,componentBase (ed e).card)-∑ e∈U,A.gainMeanOrdinary e :=
  sub_nonneg.mpr (Finset.sum_le_sum (fun e he=>A.gain_mean_ordinary_le_base e (hr e he)))

theorem TolerantSamplingDraw.gain_weak_side_ordinary_saving
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (U : Finset E)
    (hr : ∀ e∈U,2  ≤  (ed e).card) (e : E) (he : e∈U) (h3 : (ed e).card ≤ 3)
    (hU : A.usable e) (hW : A.offset e ≤ ℓ*τ) :
    (1/12:ℝ) ≤ (∑ e∈U,componentBase (ed e).card)-∑ e∈U,A.gainMeanOrdinary e := by
  have H := A.gain_side_ordinary_saving (U.erase e) (fun f hf=>hr f (Finset.mem_of_mem_erase hf))
  have HX := Finset.sum_erase_add U (fun f=>componentBase (ed f).card) he
  have HY := Finset.sum_erase_add U (A.gainMeanOrdinary) he
  have HE := A.gain_weak_low_ordinary_saving e (hr e he) h3 hU hW
  linarith only [H,HX,HY,HE]

/-- The actual clean 3×3 six tree leaves the full strict margin except
for literal all-two vertices, all rejected, where the margin is
nonnegative. The mixed and double six-charge proofs concern the exact
live catalogue supplying this same residue. -/
theorem GainCleanComponent.actual_three_three_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t) (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (ha3 : a.card=3) (hb3 : b.card=3) (hL : (componentLinks ed a b).card=5)
    (hmin : ∀ e,2  ≤  (ed e).card)
    (haU : ∀ e∈a,T.usable e) (hbU : ∀ e∈b,A.usable e) :
    let cost := (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d
    (4:ℝ)/20000 ≤ 4-cost ∨
      (rankList222 ed a ∧ rankList222 ed b ∧ (∀ e∈a,ℓ*τ<T.offset e) ∧
        (∀ e∈b,ℓ*τ<A.offset e) ∧ cost ≤ 4) := by
  classical
  dsimp only
  let rA := Q.residual C.symm T A d
  let rB := K.residual C A T c
  let DA := (∑ e∈a,rankPenalty (ed e).card)-rA
  let DB := (∑ e∈b,rankPenalty (ed e).card)-rB
  let sA := (∑ e∈a,componentBase (ed e).card)-∑ e∈a,T.gainMeanOrdinary e
  let sB := (∑ e∈b,componentBase (ed e).card)-∑ e∈b,A.gainMeanOrdinary e
  let R := DA+DB+(sA+sB)
  let tA := rankList222 ed a
  let tB := rankList222 ed b
  let fA := rankList223 ed a ∧ Q.sixFlag C.symm T A d
  let fB := rankList223 ed b ∧ K.sixFlag C A T c
  have haNon : 0 ≤ sA := T.gain_side_ordinary_saving a (fun e _=>hmin e)
  have hbNon : 0 ≤ sB := A.gain_side_ordinary_saving b (fun e _=>hmin e)
  have ⟨_,hDA,hTA⟩ := Q.actual_triple_fee C.symm T A d hs hli ha3 (fun e _=>hmin e)
  have ⟨_,hDB,hTB⟩ := K.actual_triple_fee C A T c ht hli hb3 (fun e _=>hmin e)
  have hZA (H : tA) : DA=0 := by
    have H0 := Q.actual_three_two_zero C.symm T A d hs hli (by omega) H
    have HS : (∑ e∈a,rankPenalty (ed e).card)=0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [H e he]
      norm_num [rankPenalty,starSurcharge]
    unfold DA rA
    rw [H0,HS,sub_zero]
  have hZB (H : tB) : DB=0 := by
    have H0 := K.actual_three_two_zero C A T c ht hli (by omega) H
    have HS : (∑ e∈b,rankPenalty (ed e).card)=0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [H e he]
      norm_num [rankPenalty,starSurcharge]
    unfold DB rB
    rw [H0,HS,sub_zero]
  have hRA (H : DA<1/400) : ∀ e∈a,(ed e).card ≤ 3 := by
    rcases hTA H with HA|⟨HA,_⟩
    · intro e he; rw [HA e he]; decide
    · exact rankList223_rank_le ed a HA
  have hRB (H : DB<1/400) : ∀ e∈b,(ed e).card ≤ 3 := by
    rcases hTB H with HB|⟨HB,_⟩
    · intro e he; rw [HB e he]; decide
    · exact rankList223_rank_le ed b HB
  have hNo (HA : DA<1/400) (HB : DB<1/400) :
      (1/12  ≤  sA+sB) ∨ ((∀ e∈a,ℓ*τ<T.offset e) ∧ (∀ e∈b,ℓ*τ<A.offset e)) := by
    by_cases hA : ∃ e∈a,T.offset e ≤ ℓ*τ
    · obtain ⟨e,he,hE⟩ := hA
      have HX := T.gain_weak_side_ordinary_saving a (fun f _=>hmin f) e he (hRA HA e he) (haU e he) hE
      change 1/12  ≤  sA at HX
      exact Or.inl (HX.trans (le_add_of_nonneg_right hbNon))
    by_cases hB : ∃ e∈b,A.offset e ≤ ℓ*τ
    · obtain ⟨e,he,hE⟩ := hB
      have HX := A.gain_weak_side_ordinary_saving b (fun f _=>hmin f) e he (hRB HB e he) (hbU e he) hE
      change 1/12  ≤  sB at HX
      exact Or.inl (HX.trans (le_add_of_nonneg_left haNon))
    · exact Or.inr ⟨fun e he=>lt_of_not_ge (fun H=>hA ⟨e,he,H⟩),fun e he=>lt_of_not_ge (fun H=>hB ⟨e,he,H⟩)⟩
  have hi : Function.Injective ed := by
    intro e f H
    apply hli.injective
    funext v
    simp [incidence,H]
  have hFwd : (componentLinks ed b a).card=5 := (componentLinks_card_swap _ _ _).trans hL
  have hCases := gain_six_three_margin_from_live_deficits DA DB (sA+sB) tA tB fA fB
    hDA hDB (add_nonneg haNon hbNon) hTA hTB hZA hZB ?_
  · have HR : R=4-((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
        K.residual C A T c+Q.residual C.symm T A d) := by
      unfold R DA DB sA sB rA rB
      rw [side_base_sum_three ed a ha3,side_base_sum_three ed b hb3]
      ring
    by_cases H : (4:ℝ)/20000  ≤  R
    · rw [HR] at H
      exact Or.inl H
    · rcases hCases with HF|⟨H2A,H2B,HR0⟩
      · exact (H HF).elim
      · have HD₁ : DA<1/400 := by rw [hZA H2A]; norm_num
        have HD₂ : DB<1/400 := by rw [hZB H2B]; norm_num
        rcases hNo HD₁ HD₂ with HG|⟨haR,hbR⟩
        · have HR' : R=sA+sB := by unfold R; rw [hZA H2A,hZB H2B,zero_add,zero_add]
          rw [HR'] at H
          exact (H ((by norm_num : (4:ℝ)/20000 ≤ 1/12).trans HG)).elim
        · change 0 ≤ R at HR0
          rw [HR] at HR0
          exact Or.inr ⟨H2A,H2B,haR,hbR,by linarith only [HR0]⟩
  · rintro ⟨HA,HB⟩
    rcases hNo HA HB with H|⟨haR,hbR⟩
    · exact Or.inl H
    · refine Or.inr ⟨?_,?_,?_⟩
      · rintro ⟨⟨haH,haF⟩,⟨hbH,hbF⟩⟩
        exact K.no_double_six_flag C A T c d Q hs ht hli ha3 hb3
          (le_of_eq hL.symm) haH hbH ⟨hbF,haF⟩
      · rintro ⟨⟨haH,haF⟩,hbH⟩
        exact Q.no_mixed_six_flag_when_rejected C.symm T A d hs hi ha3 hFwd hbH haH hbU haU hbR haR haF
      · rintro ⟨haH,⟨hbH,hbF⟩⟩
        exact K.no_mixed_six_flag_when_rejected C A T c ht hi hb3 hL haH hbH haU hbU haR hbR hbF

#print axioms GainCleanComponent.actual_three_three_margin
end
end FKS
