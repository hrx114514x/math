import Suite.PrattV40QuantitativeCheapWordFullWindows
import Suite.PrattV40QuantitativeActualOldWindowManyLengths
import Suite.PrattV40QuantitativeActualFixedClockMostPass
import Suite.PrattV40QuantitativeOldDeficiencyTwoClasses
import Suite.PrattV40QuantitativeStageRollingConstants
import Suite.PrattV40QuantitativeClockManyPasses

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

structure SourceStageWindowBounds (A n μ eta : ℝ) : Prop where
  log_pos : 0 < Real.log n
  old_cap : 2*A ≤ Real.log (Real.sqrt (Real.log n))
  cap_order : A ≤ n^5
  prefix_bounds : ∀ j < ⌈μ⌉₊,
    let N := sourceMultiPrefixLength n μ
    let scale := (1000:ℝ)^j*n
    N j ≤ N (⌈μ⌉₊-1) ∧ 0 < scale ∧ eta*scale/2 < n^5-A ∧
      4*scale ≤ μ*N j ∧ (N j:ℝ)*A+eta*scale/2 ≤ scale^2 ∧ μ*(N j:ℝ) ≤ 5*scale
  continuation :
    let v := Real.log n
    let s := ⌈10*v/μ⌉₊
    let J := ⌊v/μ⌋₊
    eta*v/2 < n^5-A ∧ 10*v ≤ μ*s ∧ ((s+J:ℕ):ℝ)*A+eta*v/2 ≤ v^2 ∧
      μ*((s+J:ℕ):ℝ) ≤ 12*v

def sourceStageWindowLengths (n μ : ℝ) : Finset ℕ :=
  insert ⌈10*Real.log n/μ⌉₊ ((Finset.range ⌈μ⌉₊).image (sourceMultiPrefixLength n μ))

def sourceStageBlockLength (n μ : ℝ) : ℕ :=
  sourceMultiPrefixLength n μ (⌈μ⌉₊-1) + ⌈10*Real.log n/μ⌉₊ + ⌊Real.log n/μ⌋₊

abbrev sourceWordDeficient (A μ : ℝ) (l : ℕ) (w : List ℕ) : Prop :=
  sourceCappedWordCost A w ≤ μ*l

set_option maxHeartbeats 850000 in
/-- Actual §6 induction step on the original history measure and
literal block event; only the §5 one-row gap and explicit source
window-length inequalities are inputs. -/
theorem actual_source_geometric_induction_step (eta δ : ℝ)
    (hη : 0 < eta) (hη1 : eta ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ n : ℝ in atTop,
      ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
      (h : ℕ) (b : Pratt.PrattFKLState P) (A μ : ℝ),
      n^5 ≤ h → 1 ≤ A → A ≤ n^2 → 1 ≤ 25*τ*A → 0 < μ →
      SourceStageWindowBounds A n μ eta →
      (sourceStageWindowLengths n μ).card ≤ n →
      (∀ l ∈ sourceStageWindowLengths n μ,
        0 < l ∧ 4*l ≤ h ∧ 100*A^2 ≤ l ∧ (l:ℝ) ≤ n^2) →
      0 < sourceStageBlockLength n μ → 4*sourceStageBlockLength n μ ≤ h →
      (sourceStageBlockLength n μ:ℝ) ≤ n^2 →
      (∀ l : ℕ, A ≤ l → ∀ c, (∑' t : SmoothHistory P hP l c,
        if sourceWordDeficient A μ l (smoothHistoryWord hP l c t)
        then smoothHistoryWeight hP l c t else 0) ≤ ENNReal.ofReal (Real.exp (-((l:ℝ)/A)))) →
      (∀ c, (∑' t : SmoothHistory P hP (sourceStageBlockLength n μ) c,
        if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (sourceStageBlockLength n μ) c t)
        then smoothHistoryWeight hP (sourceStageBlockLength n μ) c t else 0) ≤ ENNReal.ofReal (1-δ)) →
      (∑' t : SmoothHistory P hP h b,
       if sourceWordDeficient (n^5) ((1+ρ)*μ) h (smoothHistoryWord hP h b t)
       then smoothHistoryWeight hP h b t else 0) ≤ ENNReal.ofReal (Real.exp (-((h:ℝ)/n^5))) := by
  obtain ⟨θ,c,hθ,hθ1,hc,hClock⟩ := actual_fixed_clock_most_pass_uniform δ hδ hδ1
  obtain ⟨τ,ρ,hτ,hρ,hρ1,hCoeff⟩ := source_stage_rolling_loss_constants eta θ hη hη1 hθ hθ1
  let c₀ := min (min 1 (τ/16)) c
  have hc₀ : 0 < c₀ := lt_min (lt_min (by norm_num) (by positivity)) hc
  refine ⟨τ,ρ,hτ,hρ,hρ1,?_⟩
  filter_upwards [actual_stage_tail_two_clock_budgets 2 c₀ (by norm_num) hc₀,
    actual_old_window_deficiency_many_lengths τ hτ,eventually_ge_atTop (2:ℝ)] with n H1 H2 hn
  intro P hP h b A μ hh hA hAN hAτ hμ hW hCards hLens hb hbH hbN hOld hAd
  let B := sourceStageBlockLength n μ
  let L := sourceStageWindowLengths n μ
  let T := SmoothHistory P hP h b
  let w := smoothHistoryWord hP h b
  let E (t : T) := sourceWordDeficient (n^5) ((1+ρ)*μ) h (w t)
  let F (t : T) := sourceWordDeficient A μ h (w t)
  let G (t : T) := ∃ l ∈ L, τ*h ≤
    (((Finset.range (h-l+1)).filter (fun a => sourceWordDeficient A μ l
      (((w t).drop a).take l))).card:ℝ)
  let K (r : ℕ) (t : T) := (1-θ)*((h-r)/B:ℕ) ≤
    (((Finset.range ((h-r)/B)).filter (fun i => sourceMultiWordAdmissible n μ eta
      (((w t).drop (r+i*B)).take B))).card:ℝ)
  have hA0 : 0 < A := by linarith
  have hAh : A ≤ h := by
    have H : n^2 ≤ n^5 := by
      nlinarith [mul_nonneg (show 0 ≤ n^2 by positivity) (show 0 ≤ n^3-1 by nlinarith)]
    exact hAN.trans (H.trans hh)
  have hF := hOld h hAh b
  have hG := H2 P hP h b L (fun l => sourceWordDeficient A μ l) A
    hh hA0 hAN hAτ hCards hLens (fun l hl q => hOld l (by
      have H := (hLens l hl).2.2.1
      nlinarith) q)
  have heG : -(τ/16)*(h:ℝ)/A = -(τ/16*(h:ℝ)/A) := by ring
  rw [heG] at hG
  have hG' : (∑' t, @ite ℝ≥0∞ (G t) (Classical.propDecidable _) (smoothHistoryWeight hP h b t) 0) ≤
      ENNReal.ofReal (Real.exp (-(τ/16*(h:ℝ)/A))) := by
    refine le_trans ?_ hG
    apply ENNReal.tsum_le_tsum
    intro t
    have he : G t ↔ ∃ l ∈ L, τ*h ≤ (((Finset.range (h-l+1)).filter (fun a =>
      sourceWordDeficient A μ l (((w t).drop a).take l))).card:ℝ) := Iff.rfl
    by_cases ht : G t
    · simp only [if_pos ht,if_pos (he.mp ht),w,le_refl]
    · simp only [if_neg ht]
      exact zero_le _
  have hD := actual_old_deficiency_two_classes hP h b A c₀ (τ/16) hA0
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) F G hF hG'
  have hOK : ∀ t, E t → F t ∨ G t ∨ ∃ r ∈ Finset.range B,K r t := by
    intro t ht
    by_cases hf : F t
    · exact Or.inl hf
    by_cases hg : G t
    · exact Or.inr (Or.inl hg)
    right; right
    have hlw : (w t).length = h := smoothHistoryWord_length hP h b t
    have hOld' : μ*((w t).length:ℝ) ≤ sourceCappedWordCost A (w t) := by
      rw [hlw]
      exact le_of_lt (lt_of_not_ge hf)
    have hNew' : sourceCappedWordCost (n^5) (w t) ≤ (1+ρ)*μ*((w t).length:ℝ) := by
      rw [hlw]
      exact ht
    have hFew := source_word_new_cheap_most_admissible (w t) n μ eta A ρ τ hμ hη hρ.le
      hW.log_pos hW.old_cap hW.cap_order (by
        change B ≤ (w t).length
        rw [hlw]
        omega)
      hW.prefix_bounds hW.continuation hOld' hNew' (fun l hl => by
        rw [hlw]
        exact le_of_lt (lt_of_not_ge (fun H => hg ⟨l,hl,H⟩)))
    have hFew' : ((((Finset.range (h-B+1)).filter (fun a =>
      ¬sourceMultiWordAdmissible n μ eta (((w t).drop a).take B))).card):ℝ) ≤
        (3*τ+72*ρ/eta)*h := by
      change ((((Finset.range ((w t).length-B+1)).filter (fun a =>
        ¬sourceMultiWordAdmissible n μ eta (((w t).drop a).take B))).card):ℝ) ≤
          (3*τ+72*ρ/eta)*(w t).length at hFew
      rwa [hlw] at hFew
    obtain ⟨r,hr,N,hN,hQ⟩ := source_clock_many_passes h B hb hbH
      (fun a => sourceMultiWordAdmissible n μ eta (((w t).drop a).take B))
      (3*τ+72*ρ/eta) (by positivity) hFew'
    subst N
    rw [hCoeff] at hQ
    exact ⟨r,Finset.mem_range.mpr hr,hQ⟩
  have hKK (r : ℕ) (hr : r < B) :
      (∑' t,if K r t then smoothHistoryWeight hP h b t else 0) ≤
        ENNReal.ofReal (Real.exp (-(c₀*(h:ℝ)/B))) := by
    have H := hClock P hP B h r b (sourceMultiWordAdmissible n μ eta) hb hbH hr hAd
    refine H.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [mul_div_assoc,mul_div_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  refine H1 P hP h b A B E (fun t => F t ∨ G t) K hh hA0 hAN hb hbN
    (fun t ht => by rcases hOK t ht with hf | hg | hk
                    · exact Or.inl (Or.inl hf)
                    · exact Or.inl (Or.inr hg)
                    · exact Or.inr hk)
    ?_ hKK
  refine le_trans ?_ hD
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : F t ∨ G t
  · simp only [if_pos ht,le_refl]
  · simp only [if_neg ht,le_refl]

#print axioms actual_source_geometric_induction_step
end
end QuantitativePratt
