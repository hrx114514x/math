import Suite.PrattResumeEarlyClassifyGeometry
import Suite.PrattResumeEarlyCanonicalDyadFacts
import Suite.PrattResumeEarlyCodes

namespace Pratt
open Set Classical
noncomputable section
set_option maxHeartbeats 5500000

/-- Native classification of an actual terminal short segment. The
first outcome has absolute logarithmic growth paid by the total length;
the second preserves exactly the prefix and the marked bad-source
suffix; the third preserves every original retained word. -/
theorem pratt_early_terminal_short_classify
    (Good : ℕ→Prop) (B w : ℝ) (hB : 1000000≤B) (hw : 0≤w)
    {q r p : ℕ} {pre u : List ℕ}
    (hPre : PrattEarlyActualWord q r pre) (hR : r.Prime)
    (h : PrattEarlyShortWord r p u)
    (hLo : w≤Real.log (r:ℝ)) (hHi : Real.log (r:ℝ)≤4*(1+w)^(4/3:ℝ)) :
    let K := 136+32*(4*(1+B)^(4/3:ℝ)+B)
    Real.log (p:ℝ)≤K*(1+((pre++u).length:ℝ))^44 ∨
      (∃ (s : ℕ) (a v : List ℕ), pre++u=a++v ∧
        PrattEarlyActualWord q s a ∧ s.Prime ∧ ¬Good s ∧
        1000000≤Real.log (s:ℝ) ∧ 0<v.length ∧
        (v.length:ℝ)≤(Real.log (s:ℝ))^(1/32:ℝ) ∧ PrattEarlyShortWord s p v) ∨
      (B≤w ∧ (u.length:ℝ)≤w^(1/32:ℝ) ∧ PrattEarlyRetainedWord Good r p u) := by
  let K := 136+32*(4*(1+B)^(4/3:ℝ)+B)
  have hNon : 0≤B := (by norm_num : (0:ℝ)≤1000000).trans hB
  have hK : 0≤K := by dsimp [K]; positivity
  have hExtend (C : ℝ) (hC : C≤K) (j : ℕ) (hj : j≤(pre++u).length)
      (H : Real.log (p:ℝ)≤C*(1+(j:ℝ))^44) :
      Real.log (p:ℝ)≤K*(1+((pre++u).length:ℝ))^44 := by
    apply H.trans
    exact mul_le_mul hC (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (by exact_mod_cast hj : (j:ℝ)≤(pre++u).length) 1) 44)
      (by positivity) hK
  have hBoundC : 32*(4*(1+B)^(4/3:ℝ))+8≤K := by dsimp [K]; linarith only [hNon]
  have hBoundB : 32*B+8≤K := by
    have H : 0≤(1+B)^(4/3:ℝ) := by positivity
    dsimp [K]
    linarith only [H]
  by_cases hBW : B≤w
  · by_cases hJ : (u.length:ℝ)≤w^(1/32:ℝ)
    · by_cases hG : ∀ i<u.length,Good (readPrimePath r (u.take i))
      · exact Or.inr (Or.inr ⟨hBW,hJ,h,hG⟩)
      · push_neg at hG
        obtain ⟨i,hi,hBad⟩ := hG
        let s := readPrimePath r (u.take i)
        obtain ⟨hA,hS,hV⟩ := pratt_early_short_word_split_at h hR i hi.le
        have hs : r≤s := by
          have H := pratt_early_actual_word_length_le_terminal (pratt_early_short_to_actual hA)
          omega
        have hsL : w≤Real.log (s:ℝ) := hLo.trans
          (Real.log_le_log (by exact_mod_cast hR.pos) (by exact_mod_cast hs))
        have hNL : (u.drop i).length≤u.length := by simp
        have hVL : ((u.drop i).length:ℝ)≤(Real.log (s:ℝ))^(1/32:ℝ) :=
          ((by exact_mod_cast hNL : ((u.drop i).length:ℝ)≤u.length).trans hJ).trans
            (Real.rpow_le_rpow hw hsL (by norm_num))
        refine Or.inr (Or.inl ⟨s,pre++u.take i,u.drop i,?_,
          pratt_early_actual_word_append hPre (pratt_early_short_to_actual hA),hS,hBad,
          hB.trans (hBW.trans hsL),?_,hVL,hV⟩)
        · rw [List.append_assoc,List.take_append_drop]
        · rw [List.length_drop]
          omega
    · have HH := pratt_early_short_run_long_tail_small_cutoff
        (pratt_early_short_word_yields_run h) w 4 hw (by norm_num) hHi (lt_of_not_ge hJ).le
      exact Or.inl (hExtend _ (by
        have H : 0≤(1+B)^(4/3:ℝ) := by positivity
        norm_num
        dsimp [K]
        linarith only [H,hNon]) _ (by simp) HH)
  · have hUB : Real.log (r:ℝ)≤4*(1+B)^(4/3:ℝ) := hHi.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
        (by linarith only [lt_of_not_ge hBW]) (by norm_num : (0:ℝ)≤4/3)) (by norm_num))
    exact Or.inl (hExtend _ hBoundC _ (by simp)
      (pratt_early_bounded_short_terminal h _ (by positivity) hUB))

#print axioms pratt_early_terminal_short_classify
end
end Pratt
