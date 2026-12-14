import Suite.MatroidV10OneThirdEqThree
import Suite.MatroidV10OneThirdLow
import Suite.MatroidV10StructuredSimpleMass
import Suite.MatroidV10RigidityEqThree
import Suite.MatroidV10NoPlaneRealization
import Suite.MatroidV10NoPlaneFinish
import Suite.MatroidV10CriticalLex
import Suite.MatroidV10ReverseOmission
import Suite.MatroidExceptionVariance
import Suite.MatroidVarianceFinish

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def originalNoPlaneFactor (k : ℝ) : ℝ := k-1+1/(2*k)+1/(2*k^2)

theorem originalNoPlaneFactor_pos (k : ℝ) (hk : 4 ≤ k) : 0 < originalNoPlaneFactor k := by
  unfold originalNoPlaneFactor
  have h : (0 : ℝ) < 1/(2*k) := by positivity
  have hh : (0 : ℝ) ≤ 1/(2*k^2) := by positivity
  linarith

/-- The separate no-projective-plane improvement in Part III. -/
theorem original_no_plane_matroid_bound {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (hk : 4 ≤ Fintype.card C) (hNo : ¬HasFiniteProjectivePlane (Fintype.card C-1))
    (x : E → ℝ) (hx : x ∈ commonRankSet r) :
    (fun e => x e / originalNoPlaneFactor (Fintype.card C : ℝ)) ∈
      Critical.LawHull (commonRankIndependent r) := by
  classical
  let k : ℝ := Fintype.card C
  have hkR : 4 ≤ k := by
    dsimp [k]
    exact_mod_cast hk
  let β := originalNoPlaneFactor k
  have hβ : 0 < β := originalNoPlaneFactor_pos k hkR
  apply Classical.byContradiction
  intro hFail
  obtain ⟨G,d,f,R,y,τ,q,p,hR,hy,hτ,hyPos,hq,hLaw,hVal,hmarg,hb,hSupp,hMin⟩ :=
    lexicographic_critical_law_of_failure r hr β hβ ⟨x,hx,hFail⟩
  letI := d
  letI := f
  obtain ⟨I,n,part,localRank,hSplit,hLC,hL0,hLM,hSimple,hUnit,hD,hI⟩ :=
    structured_critical_decomposition_with_unit_slots R hR y hy hyPos hMin
  let P : Finset G := Finset.univ \ I
  have hNotI (e : G) (he : e ∈ P) : e∉I := (Finset.mem_sdiff.mp he).2
  have hSimple' c f (hf : f∈P) := hSimple c f (hNotI f hf)
  have hUnit' c f (hf : f∈P) := hUnit c f (hNotI f hf)
  have hposSample : ∃ S : Finset G, 0 < p S := by
    apply Classical.byContradiction
    intro hbad
    have h0 : ∀ S, p S = 0 := fun S =>
      le_antisymm (le_of_not_gt (fun h => hbad ⟨S,h⟩)) (hLaw.1 S)
    have hh := hLaw.2.1
    norm_num [h0] at hh
  obtain ⟨S₀,hS₀⟩ := hposSample
  let select (T : Finset G) := if 0 < p T then T else S₀
  have hSel (T : Finset G) : commonRankIndependent R (select T) := by
    by_cases ht : 0 < p T
    · simpa [select,ht] using hLaw.2.2 T ht
    · simpa [select,ht] using hLaw.2.2 S₀ hS₀
  have hOpt (o T : Finset G) (hT : commonRankIndependent R T) :
      rankLoad q T ≤ rankLoad q (select o) := by
    have hscore : Critical.matchingScore q (select o) = 1 := by
      by_cases ho : 0 < p o
      · simpa [select,ho] using hSupp o ho
      · simpa [select,ho] using hSupp S₀ hS₀
    rw [show rankLoad q (select o) = Critical.matchingScore q (select o) from rfl,hscore]
    exact hb T hT
  have hm (e : G) : (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), p o) = y e/τ := by
    rw [← hmarg e,Finset.sum_filter]
    unfold Critical.marginal
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : 0 < p o
    · simp [select,ho]
    · have hzero : p o = 0 := le_antisymm (le_of_not_gt ho) (hLaw.1 o)
      simp [hzero]
  let cover (o : Finset G) (c : C) := actualRankClosure (R c) (select o)
  let s := closureSlack y select cover
  let m := duplicateMass y select cover
  have hHit (o : Finset G) (e : G) (he : e ∉ select o) :
      ∃ c : C, R c (insert e (select o)) = R c (select o) := by
    obtain ⟨c,hc⟩ := outside_hits_actualRankClosure R q hR.mono hR.cardLe (select o)
      (hSel o) e he (hq e) (hOpt o)
    exact ⟨c,(Finset.mem_filter.mp hc).2⟩
  have hk1 : 1 < Fintype.card C := by omega
  obtain ⟨c₀,c₁,hc⟩ := Fintype.exists_pair_of_one_lt_card hk1
  have hτ0 : 0 < τ := hβ.trans hτ
  have hKeep (o : Finset G) := select_half_price_groups R hR q hq (select o) P (hSel o) (hOpt o)
  choose kept hKept using hKeep
  let a o e := (goodBlockingColors R P (select o) e).card
  let b o e := (blockerColors R (select o) e).card
  let c o e := (simpleHalfNeighbors R q P (select o) e).card
  let rr o e := retainedNat (kept o) e
  let low o e := oneThirdLow R (select o) P (kept o) e
  have hA o e (_ : e∉select o) : a o e ≤ b o e :=
    Finset.card_le_card (goodBlockingColors_subset R hR P (select o) e)
  have hB o e (he : e∉select o) : 1 ≤ b o e := by
    obtain ⟨i,hi⟩ := hHit o e he
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hC o e (_ : e∉select o) : c o e ≤ b o e :=
    (simpleHalfNeighbors_bound R hR q hq P (select o) e (hSel o) (hOpt o)).1
  have hNp o e (he : e∉P) : c o e = 0 := by
    have h0 : simpleHalfNeighbors R q P (select o) e = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro h
      exact he ((simpleHalfNeighbors_bound R hR q hq P (select o) e (hSel o) (hOpt o)).2 h).1
    simp [c,h0]
  have hOne o e (he : e∉select o) (hb' : b o e=1) : c o e=0 ∧ a o e≤rr o e+low o e := by
    have h0 : simpleHalfNeighbors R q P (select o) e = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro h
      have hh : 2 ≤ b o e := ((simpleHalfNeighbors_bound R hR q hq P (select o) e (hSel o) (hOpt o)).2 h).2.2
      omega
    refine ⟨by simp [c,h0],?_⟩
    have ha' : a o e ≤ 1 := by have ah := hA o e he; omega
    by_cases hn : kept o e=none
    · by_cases hG : (goodBlockingColors R P (select o) e).Nonempty
      · have hb0 : (blockerColors R (select o) e).card=1 := hb'
        simp [rr,retainedNat,low,oneThirdLow,hn,hG,hb0]
        exact ha'
      · have hBase : goodBlockingColors R P (select o) e = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hG
        simp [a,hBase]
    · simp [rr,retainedNat,hn]
      omega
  have hTwo o e (_ : e∈P) (he : e∉select o)
      (hb' : b o e=2) (ha' : a o e=2) (hc' : c o e=2) : 1≤rr o e := by
    have hh := (hKept o).2.2.2.2 e he hb' ha' hc'
    simp [rr,retainedNat,hh]
  have hIdentity (f : G) (hf : f∈P) : k-1+1-(k-1)*y f =
      τ*(1+∑ o : Finset G, p o*(if f∈select o then 0 else (b o f : ℝ)-1)) := by
    have hBound o := one_third_simple_slot_intersection_count R hR P n part localRank hSplit
      hL0 hLC hLM hSimple' (select o) (hSel o) f hf
    have hSelected (o : Finset G) (he : f∈select o) : b o f=Fintype.card C := by
      unfold b blockerColors
      have hh : (Finset.univ.filter (fun c : C => R c (insert f (select o)) = R c (select o))) =
          Finset.univ := Finset.filter_eq_self.mpr (fun _ _ => by rw [Finset.insert_eq_of_mem he])
      rw [hh,Finset.card_univ]
    have hh := one_third_exact_pivot_identity y p select τ hτ0 hLaw.2.1 hm f
      (oneThirdSlot n part f) (fun c => hUnit' c f hf) (fun o => b o f) hBound hSelected
    dsimp only [k]
    linarith only [hh]
  have hActual (o : Finset G) := no_plane_actual_one_realization R hR q y hq hy.1 hR.singleton
    (select o) P (hSel o) (hOpt o) c₀ c₁ hc hk n part localRank hSplit hL0 hSimple' hNo
    (kept o) (hKept o).2.2.1
  choose clip hClip using hActual
  let Δ (o : Finset G) (f : G) := k-1-rankLoad (clip o) (groupOfPivot (kept o) f)
  let deficit o := ∑ f ∈ select o∩P, Δ o f
  have hSlot (o : Finset G) :
      (∑ f ∈ select o ∩ P, (1-(k-1)*y f)) ≤ (s o-deficit o) +
      ∑ e ∈ Finset.univ \ select o, y e*((a o e : ℝ)-(rr o e : ℝ)) := by
    have hh := rigidity_actual_slot_charge_with_deficits R hR q y hq hy.1 (select o) P
      (hSel o) (hOpt o) c₀ c₁ hc hk1 n part localRank hSplit hL0 hLC hLM hSimple' hUnit'
      (kept o) (hKept o).2.2.1 (hKept o).1 (hKept o).2.1 (clip o) (hClip o).1
    change (∑ f ∈ select o∩P, (1-(k-1)*y f)) + deficit o ≤ _ at hh
    have hEq : closureSlack y (fun _ : Unit => select o)
        (fun (_ : Unit) c => actualRankClosure (R c) (select o)) () = s o := rfl
    rw [hEq] at hh
    change _ ≤ _ + ∑ e ∈ Finset.univ \ select o, y e*((a o e : ℝ)-(rr o e : ℝ)) at hh
    linarith only [hh]
  have hLow := one_third_low_expected R hR q y P hq hy.1.1 p select τ hLaw.1 hSel hOpt hm kept
    (fun o => (hKept o).2.2.2.1)
  have hTotal := one_third_expected_charge y P p select τ (k-1) hτ0 hy.1.1 hLaw.1 hm
    a b c rr low (fun o => s o-deficit o) hB hA hC hNp hOne hTwo hIdentity hSlot hLow
  have hSnonneg o : 0 ≤ s o := by
    have hface (c : C) : rankLoad y (cover o c) ≤ (select o).card := by
      have hh := hy.1.2 c (cover o c)
      change rankLoad y (cover o c) ≤ (R c (actualRankClosure (R c) (select o)) : ℝ) at hh
      rw [actualRankClosure_rank (R c) (hR.mono c) (hR.submod c), hSel o c] at hh
      exact hh
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hface c)
    simpa [s,closureSlack,rankLoad,nsmul_eq_mul] using sub_nonneg.mpr hh
  have hMnonneg o : 0 ≤ m o := by
    unfold m duplicateMass
    apply Finset.sum_nonneg
    intro e he
    obtain ⟨c,hc⟩ := hHit o e (Finset.mem_filter.mp he).2
    have hCount : 1 ≤ copies (cover o) e :=
      Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩⟩
    have hh : (1 : ℝ) ≤ copies (cover o) e := by exact_mod_cast hCount
    exact mul_nonneg (sub_nonneg.mpr hh) (hyPos e).le
  let T := τ*(∑ o : Finset G, p o*(s o + m o))
  have hT : 0 ≤ T := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (hLaw.1 o) (add_nonneg (hSnonneg o) (hMnonneg o))))
  let X := ∑ e : G, y e
  let D := k*X-Fintype.card G
  let V := ∑ e : G,(k*y e-1)^2
  let Ccost := τ*(∑ o : Finset G, p o*(s o+2*m o))
  have hX : 0 < X := by
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun e _ => hy.1.1 e))
    intro h
    have hle : X ≤ 0 := h.symm.le
    have hz (e : G) : y e = 0 := by
      have hh := Finset.single_le_sum (f := y) (fun e _ => hy.1.1 e) (Finset.mem_univ e)
      exact le_antisymm (hh.trans hle) (hy.1.1 e)
    have hZero : Critical.objective q y = 0 := by simp [Critical.objective,hz]
    exact hτ0.ne' (hVal.symm.trans hZero)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hP : X-2*D ≤ rankLoad y P := by
    have hh : rankLoad y P + rankLoad y I = X := Finset.sum_sdiff (Finset.subset_univ _)
    change rankLoad y I ≤ 2*D at hI
    linarith only [hh,hI]
  have hRealM (o : Finset G) :
      m o = ∑ e ∈ Finset.univ \ select o, y e*((b o e : ℝ)-1) := by
    unfold m duplicateMass
    rw [Finset.sdiff_eq_filter]
    apply Finset.sum_congr rfl
    intro e _
    have hh : copies (cover o) e = b o e := by
      unfold copies b blockerColors
      congr 1
      ext c
      simp [cover,actualRankClosure]
    rw [hh,mul_comm]
  let Tdef := τ*(∑ o : Finset G,p o*deficit o)
  have hCharge : (τ-(k-1))*rankLoad y P+Tdef ≤ Ccost := by
    unfold Ccost Tdef
    simp_rw [hRealM]
    have hEq :
        (∑ o : Finset G,p o*(s o-deficit o+2*(∑ e ∈ Finset.univ \ select o, y e*((b o e : ℝ)-1)))) =
        (∑ o : Finset G,p o*(s o+2*(∑ e ∈ Finset.univ \ select o, y e*((b o e : ℝ)-1)))) -
          ∑ o : Finset G,p o*deficit o := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [hEq,mul_sub] at hTotal
    linarith only [hTotal]
  have hGap : (k-1+1/k-τ)*X = (k-1)/k^2*(D+V)+T :=
    closure_budget y p select cover τ hτ0.ne' (by linarith) hLaw.2.1 hm
      (fun o e he c => subset_actualRankClosure (R c) (select o) he)
  have hCcost : Ccost ≤ 2*T := by
    have hsub : (∑ o : Finset G, p o*(s o+2*m o)) ≤
        2*(∑ o : Finset G, p o*(s o+m o)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o _
      have h := mul_le_mul_of_nonneg_left (show s o+2*m o ≤ 2*(s o+m o) by
        linarith only [hSnonneg o]) (hLaw.1 o)
      linarith only [h]
    calc
      Ccost ≤ τ*(2*(∑ o : Finset G, p o*(s o+m o))) := mul_le_mul_of_nonneg_left hsub hτ0.le
      _ = 2*T := by unfold T; ring
  have hWeightedCount :
      (∑ o : Finset G, p o*((select o∩P).card:ℝ)) = rankLoad y P/τ := by
    have hh (o : Finset G) : select o∩P=P.filter (fun e => e∈select o) := by
      ext e; simp [and_comm]
    simp only [hh,Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.mul_sum,Finset.sum_filter]
    unfold rankLoad
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    have he := hm e
    rw [Finset.sum_filter] at he
    simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    simpa only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_ite,mul_one,mul_zero] using he
  have hDef : rankLoad y P/(2*k-3)≤Tdef := by
    have hSample (o : Finset G) : (1/(2*k-3))*((select o∩P).card:ℝ)≤deficit o := by
      have hh := Finset.sum_le_sum (s := select o∩P) (fun f hf => (hClip o).2 f hf)
      simpa [deficit,Δ,nsmul_eq_mul,mul_comm] using hh
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset G)))
      (fun o _ => mul_le_mul_of_nonneg_left (hSample o) (hLaw.1 o))
    have hEq :
        (∑ o : Finset G,p o*((1/(2*k-3))*((select o∩P).card:ℝ))) =
          (1/(2*k-3))*(rankLoad y P/τ) := by
      rw [← hWeightedCount,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [hEq] at hSum
    have hh := mul_le_mul_of_nonneg_left hSum hτ0.le
    have hScale : τ*((1/(2*k-3))*(rankLoad y P/τ))=rankLoad y P/(2*k-3) := by
      field_simp [hτ0.ne',show 2*k-3≠0 by linarith] <;> ring
    rwa [hScale] at hh
  have hEnd := no_plane_general_finish k X D V (rankLoad y P) τ T Ccost Tdef hkR hX hV
    (Finset.sum_nonneg (fun e _ => hy.1.1 e)) hP hGap hDef hCharge hCcost
  exact (not_lt_of_ge hEnd) hτ

#print axioms original_no_plane_matroid_bound
end
end MatroidBounds
