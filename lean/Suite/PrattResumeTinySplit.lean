import Suite.PrattResumeTinyEarlyWindows

namespace Pratt
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_tiny_word_take (b : ℝ) (q : ℕ) (w : List ℕ) (hW : prattTinyWord b q w) (i : ℕ) :
    prattTinyWord b q (w.take i) := by
  induction w generalizing q i with
  | nil => simpa only [List.take_nil] using hW
  | cons m w ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨hW.1,hW.2.1,ih _ hW.2.2 i⟩

theorem pratt_tiny_word_drop (b : ℝ) (q : ℕ) (w : List ℕ) (hW : prattTinyWord b q w) (i : ℕ) :
    prattTinyWord b (readPrimePath q (w.take i)) (w.drop i) := by
  induction w generalizing q i with
  | nil => simp [prattTinyWord]
  | cons m w ih =>
    cases i with
    | zero => exact hW
    | succ i => exact ih _ hW.2.2 i

/-- Every original tiny word is either genuinely before the first
    frontier, between the first and second frontiers, or splits exactly
    at its second frontier with a shorter tiny suffix. -/
theorem pratt_tiny_first_second_split (b : ℝ) (q h : ℕ) (w : List ℕ)
    (hq : 0 < q) (hU : 1<Real.log (q:ℝ)) (hW : prattTinyWord b q w) :
    prattTinyBefore b q w ∨ prattTinyAfterEarly b q h w ∨
      ∃ a z : List ℕ,a++z=w ∧ prattTinyStopped b q h a ∧ a≠[] ∧
        z.length < w.length ∧ prattTinyWord b (readPrimePath q a) z := by
  classical
  let hit (i : ℕ) := i≤w.length ∧
    (Real.log (q:ℝ))^4≤(readPrimePath q (w.take i):ℝ)/(q:ℝ)
  by_cases H : ∃ i,hit i
  · let f := Nat.find H
    have Hf : hit f := Nat.find_spec H
    have Hf₁ : f≤w.length := Hf.1
    have Hf₀ : 0 < f := by
      by_contra! HF
      have Ef : f=0 := Nat.eq_zero_of_le_zero HF
      have H' := Hf.2
      rw [Ef,List.take_zero,readPrimePath,div_self (by exact_mod_cast hq.ne')] at H'
      exact (not_le_of_gt (one_lt_pow₀ hU (by norm_num : 4≠0))) H'
    have hFirst (i : ℕ) (hi : i < f) :
        (readPrimePath q (w.take i):ℝ)/(q:ℝ)<(Real.log (q:ℝ))^4 := by
      apply lt_of_not_ge
      intro HH
      exact (Nat.find_min H hi) ⟨hi.le.trans Hf₁,HH⟩
    by_cases Hearly : w.length-f < h
    · refine Or.inr (Or.inl ⟨w.length-f,Hearly,hW,?_,Nat.sub_le _ _,?_,?_⟩)
      · have E : w.length-(w.length-f)=f := by omega
        rwa [E]
      · have E : w.length-(w.length-f)=f := by omega
        rw [E]
        exact Hf.2
      · have E : w.length-(w.length-f)=f := by omega
        rw [E]
        exact hFirst
    · let a := w.take (f+h)
      let z := w.drop (f+h)
      have hFH : f+h≤w.length := by omega
      have ha : a.length=f+h := by unfold a; rw [List.length_take,Nat.min_eq_left hFH]
      have hAF : a.length-h=f := by rw [ha,Nat.add_sub_cancel]
      have hA : a≠[] := by intro E; rw [E,List.length_nil] at ha; omega
      have hz : z.length < w.length := by unfold z; rw [List.length_drop]; omega
      refine Or.inr (Or.inr ⟨a,z,List.take_append_drop _ _,?_,hA,hz,pratt_tiny_word_drop b q w hW _⟩)
      refine ⟨pratt_tiny_word_take b q w hW _,by rw [hAF]; exact Hf₀,by omega,?_,?_⟩
      · rw [hAF]
        unfold a
        rw [List.take_take,Nat.min_eq_left (by omega)]
        exact Hf.2
      · rw [hAF]
        intro i hi
        unfold a
        rw [List.take_take,Nat.min_eq_left (by omega)]
        exact hFirst i hi
  · exact Or.inl ⟨hW,fun i hi=>lt_of_not_ge (fun HE=>H ⟨i,hi,HE⟩)⟩

#print axioms pratt_tiny_first_second_split
end
end Pratt
