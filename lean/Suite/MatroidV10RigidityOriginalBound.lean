import Suite.MatroidV10OneThirdEqThree
import Suite.MatroidV10OneThirdLow
import Suite.MatroidV10RigidityOneRealization
import Suite.MatroidV10RigidityExceptionalRows
import Suite.MatroidV10RigidityEqThree
import Suite.MatroidV10RigidityGlobalFinish
import Suite.MatroidV10RigiditySmallMass
import Suite.MatroidV10RigidityPivotCharge
import Suite.MatroidV10CriticalLex
import Suite.MatroidV10ReverseOmission
import Suite.MatroidExceptionVariance
import Suite.MatroidVarianceFinish

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def originalRigidityFactor (k : ℝ) : ℝ := k-1+1/(2*k)+5/k^2

theorem originalRigidityFactor_pos (k : ℝ) (hk : 4 ≤ k) : 0 < originalRigidityFactor k := by
  unfold originalRigidityFactor
  have h : (0 : ℝ) < 1/(2*k) := by positivity
  have h' : (0 : ℝ) ≤ 5/k^2 := by positivity
  linarith

/-- Part III of the original weighted matroid manuscript, with explicit remainder. -/
theorem original_rigidity_matroid_bound {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (hk : 4 ≤ Fintype.card C)
    (x : E → ℝ) (hx : x ∈ commonRankSet r) :
    (fun e => x e / originalRigidityFactor (Fintype.card C : ℝ)) ∈
      Critical.LawHull (commonRankIndependent r) := by
  classical
  let k : ℝ := Fintype.card C
  have hkR : 4 ≤ k := by
    dsimp [k]
    exact_mod_cast hk
  let β := originalRigidityFactor k
  have hβ : 0 < β := originalRigidityFactor_pos k hkR
  apply Classical.byContradiction
  intro hFail
  obtain ⟨G,d,f,R,y,τ,q,p,hR,hy,hτ,hyPos,hq,hLaw,hVal,hmarg,hb,hSupp,hMin⟩ :=
    lexicographic_critical_law_of_failure r hr β hβ ⟨x,hx,hFail⟩
  letI := d
  letI := f
  obtain ⟨I,top,n,part,localRank,hSplit,hLC,hL0,hLM,block,blockRank,hTrace,hBlock,hBlockMass,
    hBlockRank,hRange,hCov,hDis,hI,hP0⟩ :=
    structured_critical_decomposition_with_multiplicity R hR y hy hyPos hMin
  let P : Finset G := Finset.univ \ I
  let one := rigiditySummandOne n blockRank
  let DType := Σ c : C, Fin (n c)
  have hNotI (e : G) (he : e ∈ P) : e∉I := (Finset.mem_sdiff.mp he).2
  have hOneHas (c : C) (e : G) (h : one c (part c e)) : ∃ t, (t : DType).1=c ∧ e∈block t := by
    obtain ⟨j,hj,_⟩ := h
    refine ⟨⟨c,j⟩,rfl,?_⟩
    rw [hBlock]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
  have hFiber (c : C) (b : Fin (n c+1)) (j : Fin (n c)) (h : j.val=b.val) :
      Finset.univ.filter (fun e => part c e=b) = block ⟨c,j⟩ := by
    rw [hBlock]
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h,Fin.ext_iff]
  have hTightOne (c : C) (e : G) (he : e∈P) : one c (part c e) := by
    obtain ⟨j,hj,hrj⟩ := hP0 c e (hNotI e he)
    rw [hBlock] at hj
    exact ⟨j,(Finset.mem_filter.mp hj).2.symm,hrj⟩
  have hUnit' (c : C) (e : G) (he : e∈P) : rankLoad y (oneThirdSlot n part e c)=1 := by
    obtain ⟨j,hj,hRj⟩ := hTightOne c e he
    change rankLoad y (Finset.univ.filter (fun f => part c f = part c e))=1
    rw [hFiber c _ j hj,(hBlockMass ⟨c,j⟩).1,hRj,Nat.cast_one]
  have hSimple' (c : C) (e : G) (he : e∈P) (F : Finset G) (hSame : ∀ f∈F, part c f=part c e) :
      localRank c (part c e) F≤1 := by
    obtain ⟨j,hj,hrj⟩ := hTightOne c e he
    have hs : F⊆block ⟨c,j⟩ := by
      rw [← hFiber c _ j hj]
      exact fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSame f hf⟩
    rw [← direct_sum_same_part_rank (part c) (localRank c) (R c) (hSplit c) (hL0 c)
      F (part c e) hSame]
    exact (hR.mono c hs).trans ((hBlockRank ⟨c,j⟩).trans hrj).le
  have hCap (c : C) (b : Fin (n c+1)) (hb : one c b) :
      rankLoad y (Finset.univ.filter (fun e => part c e=b))≤1 := by
    obtain ⟨j,hj,hjR⟩ := hb
    rw [hFiber c b j hj,(hBlockMass ⟨c,j⟩).1,hjR,Nat.cast_one]
  have hSep (e f : G) (h : ∀ c, part c e=part c f) (t : DType) :
      e∈block t ↔ f∈block t := by
    rw [hBlock]
    simp [h t.1]
  have hSingleton (c : C) (e : G) : R c {e}=1 := by
    have hh := hy.1.2 c {e}
    have hr := hR.singleton c e
    simp only [rankLoad,Finset.sum_singleton] at hh
    have hp := hyPos e
    by_cases hn : R c {e}=1
    · exact hn
    · have h0 : R c {e}=0 := by omega
      rw [h0,Nat.cast_zero] at hh
      exact False.elim (not_le_of_gt hp hh)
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
  have hActual (o : Finset G) := rigidity_actual_one_realization R hR q y hq hy.1 hSingleton
    (select o) P (hSel o) (hOpt o) c₀ c₁ hc hk n part localRank hSplit hL0 hSimple' one hCap
    block hTrace hSep (kept o) (hKept o).2.2.1 (hKept o).1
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
  let num := (Fintype.card DType : ℝ)
  let Y := 2*(k*X-num)
  let excess := Y-rankLoad y (Finset.univ\P)
  let δ := 1/(2*k)
  let L : Finset G := Finset.univ.filter (fun e => δ<y e)
  have hPpart : rankLoad y (Finset.univ\P)+rankLoad y P=X := Finset.sum_sdiff (Finset.subset_univ _)
  have hDim : (Fintype.card G : ℝ)≤num := by
    have hh := LinearMap.finrank_le_finrank_of_injective hTrace
    have hd' : Fintype.card G ≤ Fintype.card DType := by simpa [DType] using hh
    change (Fintype.card G : ℝ) ≤ (Fintype.card DType : ℝ)
    exact_mod_cast hd'
  have hD0 : (Fintype.card G : ℝ)≤k*X := by
    have hEvery (c : C) := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n c))))
      (fun j _ => show (1:ℝ)≤rankLoad y (block ⟨c,j⟩) by
        rw [(hBlockMass _).1]; exact_mod_cast (hBlockMass _).2)
    have hB (c : C) : rankLoad y (top c)=(∑ j : Fin (n c),rankLoad y (block ⟨c,j⟩)) := by
      have hTop : top c = (Finset.univ : Finset (Fin (n c))).biUnion (fun j => block ⟨c,j⟩) := by
        ext e
        constructor
        · intro he
          obtain ⟨j,hj⟩ := hCov c e he
          exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
        · intro he
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
          exact hRange ⟨c,j⟩ hj
      rw [hTop]
      unfold rankLoad
      exact Finset.sum_biUnion (fun i _ j _ hj => hDis _ i j hj)
    have hN' : num ≤ k*X := by
      have hn : num=(∑ c : C,(n c:ℝ)) := by
        unfold num DType
        rw [Fintype.card_sigma]
        simp [Nat.cast_sum]
      rw [hn]
      calc
        _ ≤ ∑ c : C,rankLoad y (top c) := by
          apply Finset.sum_le_sum
          intro c _
          rw [hB]
          simpa [nsmul_eq_mul] using hEvery c
        _ ≤ ∑ c : C,X := Finset.sum_le_sum (fun c _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hy.1.1 e))
        _ = _ := by simp [k,nsmul_eq_mul]
    exact hDim.trans hN'
  obtain ⟨ex,hEx,hExI,hExP,hExY⟩ :=
    rigidity_exceptional_rows_count n part block top blockRank y hy.1.1 hBlock hBlockMass hRange hCov hDis I hI
  have hExP' (e : G) (he : e∉P) : 1≤ex e := hExI e (by simpa [P] using he)
  have hEx0 (e : G) (he : e∈P) : ex e=0 := hExP e (hNotI e he)
  have hExLower : rankLoad y (Finset.univ\P)≤∑ e : G,ex e*y e := by
    unfold rankLoad
    rw [Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : e∈P
    · simp [he,hEx0 e he]
    · simpa [he] using mul_le_mul_of_nonneg_right (hExP' e he) (hy.1.1 e)
  have hExUpper : 0≤excess := sub_nonneg.mpr (hExLower.trans hExY)
  have hExEq (e : G) : ex e=∑ c : C, if ¬one c (part c e) then (1:ℝ) else 0 := by
    rw [hEx]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : one c (part c e) <;> simp [one,h]
  obtain ⟨U,j,jp,missing,hAll,hJ,hU,hCount,hMiss⟩ :=
    rigidity_across_realizations_counts (fun c => Fin (n c+1)) part (fun e => δ<y e) P one y hy.1.1
      δ (by positivity) ((div_lt_iff₀ (by positivity : 0<2*k)).mpr (by linarith))
      hTightOne hCap block Sigma.fst hTrace hOneHas
      (by intro t e f he hf; rw [hBlock] at he hf;
          exact Fin.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      (by rintro ⟨a,i⟩ ⟨c,j⟩ h e he hf; change a=c at h; subst c
          by_cases hh : i=j
          · subst j; rfl
          · exact False.elim (Finset.disjoint_left.mp (hDis _ _ _ hh) he hf))
      ex hExEq hExP' hEx0 Y hExY
  have hPivot : (rankLoad y P-rankLoad y (U∩P)-rankLoad y (Finset.univ\L))/2 ≤ k*Tdef := by
    apply rigidity_bad_pivots_expected_charge k τ (by linarith) hτ0 y hy.1.1 P L U p hLaw.1 select Δ
    · intro e
      have hh := hm e
      rw [Finset.sum_filter] at hh
      simpa only [mul_ite,mul_one,mul_zero] using hh
    · exact fun o e he => (hClip o).2.1 e he
    · intro o e he heL heU
      apply le_of_not_gt
      intro hND
      have hG := (hClip o).2.2 e he hND
      exact heU (hAll _ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hKept o).1 e he⟩))
  have hSmall := rigidity_small_count_and_mass y k (by linarith) (Finset.univ\L)
    (fun e he => le_of_not_gt (fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have hLSmall : (Finset.univ\L).card + Fintype.card {e : G // δ<y e}=Fintype.card G := by
    have hL : Fintype.card {e : G // δ<y e}=L.card := by simp [L,Fintype.card_subtype]
    rw [hL,Finset.card_sdiff (Finset.subset_univ L),Finset.card_univ]
    have h := Finset.card_le_univ L
    omega
  have hCount' : (jp:ℝ) ≤ j+(num-Fintype.card G)+(Finset.univ\L).card := by
    change jp+Fintype.card {e : G // δ<y e}≤Fintype.card DType+j at hCount
    have hh : jp+Fintype.card G≤Fintype.card DType+j+(Finset.univ\L).card := by omega
    have hh' : (jp:ℝ)+(Fintype.card G:ℝ)≤num+j+(Finset.univ\L).card := by
      change (jp:ℝ)+(Fintype.card G:ℝ)≤(Fintype.card DType:ℝ)+j+(Finset.univ\L).card
      exact_mod_cast hh
    linarith only [hh']
  have hU' : rankLoad y (U∩P)+rankLoad y (U\P)=rankLoad y U := by
    unfold rankLoad
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun e he hf =>
      (Finset.mem_sdiff.mp hf).2 (Finset.mem_inter.mp he).2))]
    congr 1
    ext e
    by_cases he : e∈P <;> simp [he]
  have hTV : 0≤Tdef := mul_nonneg hτ0.le
    (Finset.sum_nonneg (fun o _ => mul_nonneg (hLaw.1 o)
      (Finset.sum_nonneg (fun f hf => (hClip o).2.1 f hf))))
  have hτd : k-1<τ := by
    have hb' : k-1≤β := by
      unfold β originalRigidityFactor
      have h1 : 0≤1/(2*k) := by positivity
      have h2 : 0≤5/k^2 := by positivity
      linarith only [h1,h2]
    exact hb'.trans_lt hτ
  have hEnd := rigidity_finish_unnormalized k X (Fintype.card G) num V τ (rankLoad y P) Tdef
    (rankLoad y (U∩P)) (rankLoad y (Finset.univ\L)) (Finset.univ\L).card j jp missing excess
    (rankLoad y (U\P)) T hkR hX hτd hDim hD0 hV
    ⟨Finset.sum_nonneg (fun e _ => hy.1.1 e),
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hy.1.1 e)⟩
    hTV hT hGap (hCharge.trans hCcost) hExUpper
    (by dsimp [excess,Y]; linarith only [hPpart]) hJ (by rwa [hU']) hCount' hMiss
    ⟨Finset.sum_nonneg (fun e _ => hy.1.1 e),
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hy.1.1 e)⟩
    hSmall.1 hSmall.2 hPivot
  exact (not_lt_of_ge hEnd) hτ

#print axioms original_rigidity_matroid_bound
end
end MatroidBounds
