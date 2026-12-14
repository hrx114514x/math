import Suite.MatroidV10PointwiseCharge
import Suite.MatroidV10CriticalLex
import Suite.MatroidV10ReverseOmission
import Suite.MatroidExceptionVariance
import Suite.MatroidVarianceFinish

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def originalFactor (k : ℝ) : ℝ := k-1+1/k-1/(k*(1+L k))

theorem originalFactor_pos (k : ℝ) (hk : 4 ≤ k) : 0 < originalFactor k := by
  have hk' : 0 < k := by linarith
  have hL : (3 : ℝ) ≤ L k := le_max_left _ _
  have hD : k ≤ k*(1+L k) := by
    nlinarith only [mul_nonneg hk'.le (show 0 ≤ L k by linarith)]
  have hRec := one_div_le_one_div_of_le hk' hD
  unfold originalFactor
  linarith

/-- Part I of the original weighted matroid manuscript: the stated
    finite common-independent-set polytope inclusion, with the original
    improvement factor, for actual loopless matroid rank functions. -/
theorem original_weighted_matroid_bound {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (hk : 4 ≤ Fintype.card C)
    (x : E → ℝ) (hx : x ∈ commonRankSet r) :
    (fun e => x e / originalFactor (Fintype.card C : ℝ)) ∈
      Critical.LawHull (commonRankIndependent r) := by
  classical
  let k : ℝ := Fintype.card C
  have hkR : 4 ≤ k := by
    dsimp [k]
    exact_mod_cast hk
  let β := originalFactor k
  have hβ : 0 < β := originalFactor_pos k hkR
  apply Classical.byContradiction
  intro hFail
  obtain ⟨G,d,f,R,y,τ,q,p,hR,hy,hτ,hyPos,hq,hLaw,hVal,hmarg,hb,hSupp,hMin⟩ :=
    lexicographic_critical_law_of_failure r hr β hβ ⟨x,hx,hFail⟩
  letI := d
  letI := f
  obtain ⟨I,n,part,localRank,hSplit,hLC,hL0,hLM,hSimple,hD,hI⟩ :=
    structured_critical_decomposition R hR y hy hyPos hMin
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
  let omitted (o : Finset G) := cheapParallelLoad R q y (select o)
  have hHit (o : Finset G) (e : G) (he : e ∉ select o) :
      ∃ c : C, R c (insert e (select o)) = R c (select o) := by
    obtain ⟨c,hc⟩ := outside_hits_actualRankClosure R q hR.mono hR.cardLe (select o)
      (hSel o) e he (hq e) (hOpt o)
    exact ⟨c,(Finset.mem_filter.mp hc).2⟩
  have hOmit : (∑ o : Finset G, p o * omitted o) ≤ 2*(∑ o : Finset G,p o*m o) := by
    have h := expected_parallel_omissions_budget R q y hR.mono hR.submod hR.cardLe hR.step
      p select τ hy.1.1 hLaw.1 hm hSel hOpt hHit
    dsimp only at h
    have hEq (o : Finset G) : omitted o =
        ∑ e : G, ∑ f : G, if (q e < q f ∧ ∃ c, R c {f}=1 ∧ R c {e}=1 ∧ R c {f,e}≤1) ∧ f ∈ select o then y e else 0 := by
      unfold omitted cheapParallelLoad
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      by_cases hh : cheaperParallel R q e f ∧ f ∈ select o
      · simp only [if_pos hh,if_pos (show (q e < q f ∧ ∃ c, R c {f}=1 ∧ R c {e}=1 ∧ R c {f,e}≤1) ∧ f ∈ select o from hh)]
      · simp only [if_neg hh,if_neg (show ¬((q e < q f ∧ ∃ c, R c {f}=1 ∧ R c {e}=1 ∧ R c {f,e}≤1) ∧ f ∈ select o) from hh)]
    simp_rw [hEq]
    exact h
  have hk1 : 1 < Fintype.card C := by omega
  obtain ⟨c₀,c₁,hc⟩ := Fintype.exists_pair_of_one_lt_card hk1
  have hPointwise (o : Finset G) := pointwise_actual_matroid_charge R hR q y hy.1 hq
    (select o) I (hSel o) (hOpt o) c₀ c₁ hc hk1 n part localRank hSplit hL0 hLC hSimple
  have hτ0 : 0 < τ := hβ.trans hτ
  have hTotal := expected_total_matroid_charge y I p select τ (k-1) hτ0 hLaw.1 hLaw.2.1
    hm s m omitted hPointwise hOmit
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
  have hO : τ * (∑ o : Finset G, p o*(s o+3*m o)) ≤ 3*T := by
    have hpoint (o : Finset G) : s o+3*m o ≤ 3*(s o+m o) := by linarith only [hSnonneg o]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun o _ => mul_le_mul_of_nonneg_left (hpoint o) (hLaw.1 o))
    have hsum : (∑ o : Finset G,p o*(3*(s o+m o))) = 3*(∑ o : Finset G,p o*(s o+m o)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsum] at hh
    calc
      _ ≤ τ*(3*(∑ o : Finset G,p o*(s o+m o))) := mul_le_mul_of_nonneg_left hh hτ0.le
      _ = _ := by unfold T; ring
  let X := ∑ e : G, y e
  let D := k*X-Fintype.card G
  let V := ∑ e : G,(k*y e-1)^2
  let Δ := ∑ e ∈ I, y e*(1-(k-1)*y e)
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
  have hCharge : (τ-(k-1))*X ≤ Δ + 3*T :=
    hTotal.trans (add_le_add_left hO _)
  have hΔ : Δ ≤ 2*D/k+(k-1)/k*Real.sqrt (2*D*V/k) :=
    exception_variance y I k D (by linarith) hD hy.1.1 hI
  have hGap : (k-1+1/k-τ)*X = (k-1)/k^2*(D+V)+T :=
    closure_budget y p select cover τ hτ0.ne' (by linarith) hLaw.2.1 hm
      (fun o e he c => subset_actualRankClosure (R c) (select o) he)
  have hEnd := variance_finish k X D V T Δ τ hkR hX hD hV hT hGap hΔ hCharge
  exact (not_lt_of_ge hEnd) hτ

#print axioms original_weighted_matroid_bound
end
end MatroidBounds
