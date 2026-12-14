import Suite.PrattResumeCutoffWordExact
import Suite.PrattResumePressureCriticalMomentBase

namespace Pratt

/-- Cutoff 2 is precisely the original unrestricted Pratt height. -/
theorem full_height_eq_cutoff_two (p : ℕ) : cutoffHeight 2 p=height p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p≤2
    · rw [cutoffHeight,if_pos (Or.inl hp),height,if_pos hp]
    · rw [cutoffHeight,if_neg (by omega),height_step (by omega)]
      rw [Finset.sup_attach _ (fun q => cutoffHeight 2 q + 1)]
      have E : (children p).filter (fun q=>2≤q)=children p :=
        Finset.filter_eq_self.mpr (fun q hq=>(child_prime hq).two_le)
      rw [E]
      exact Finset.sup_congr rfl (fun q hq => congrArg (·+1) (ih q (child_lt hq)))

theorem cutoffPrimeWord_suffix {Y q : ℕ} {w : List ℕ} (W : cutoffPrimeWord Y q w)
    (i : ℕ) (hi : i≤w.length) :
    cutoffPrimeWord Y (readPrimePath q (w.take i)) (w.drop i) := by
  constructor
  · intro m hm
    exact W.1 m (List.mem_of_mem_drop hm)
  · intro j hj
    have E := W.2 (i+j) (by simp only [List.length_drop] at hj; omega)
    rw [List.take_add,readPrimePath_append] at E
    exact E

theorem cutoffPrimeWord_prefix {Y q : ℕ} {w : List ℕ} (W : cutoffPrimeWord Y q w)
    (i : ℕ) (hi : i≤w.length) : cutoffPrimeWord Y q (w.take i) := by
  constructor
  · intro m hm
    exact W.1 m (List.mem_of_mem_take hm)
  · intro j hj
    rw [List.length_take_of_le hi] at hj
    rw [List.take_take, min_eq_left hj]
    exact W.2 _ (hj.trans hi)

/-- Original §3: take the last h links of the true unrestricted
longest word. There is no assumed depth certificate. -/
theorem pratt_exact_height_word_iff (p h : ℕ) (hp : p.Prime) :
    h≤height p ↔ ∃ q w, cutoffPrimeWord 2 q w ∧ readPrimePath q w=p ∧ w.length=h := by
  constructor
  · intro hh
    obtain ⟨q,w,hW,hEnd,hLen⟩ := (cutoff_height_ge_iff_actual_word 2 p h hp hp.two_le).mp
      (by simpa only [full_height_eq_cutoff_two] using hh)
    let i := w.length-h
    have hi : i≤w.length := Nat.sub_le _ _
    refine ⟨readPrimePath q (w.take i),w.drop i,cutoffPrimeWord_suffix hW i hi,?_,?_⟩
    · rw [← readPrimePath_append,List.take_append_drop,hEnd]
    · rw [List.length_drop]
      dsimp [i]
      omega
  · rintro ⟨q,w,hW,hEnd,hLen⟩
    rw [←full_height_eq_cutoff_two]
    exact (cutoff_height_ge_iff_actual_word 2 p h hp hp.two_le).mpr
      ⟨q,w,hW,hEnd,hLen.ge⟩

/-- An arbitrary split is still two genuine prime words with the same
terminal, and the split point has at least i genuine links of history. -/
theorem pratt_exact_word_cut {q : ℕ} {w : List ℕ} (W : cutoffPrimeWord 2 q w)
    (i : ℕ) (hi : i≤w.length) :
    let r := readPrimePath q (w.take i)
    cutoffPrimeWord 2 q (w.take i) ∧ cutoffPrimeWord 2 r (w.drop i) ∧
      readPrimePath r (w.drop i)= readPrimePath q w ∧ i≤height r := by
  dsimp
  have H := cutoffPrimeWord_prefix W i hi
  have prime := (W.2 i hi).2
  refine ⟨H,cutoffPrimeWord_suffix W i hi,?_,?_⟩
  · rw [←readPrimePath_append,List.take_append_drop]
  · exact (pratt_exact_height_word_iff _ _ prime).mpr
      ⟨q,w.take i,H,rfl,List.length_take_of_le hi⟩

#print axioms pratt_exact_height_word_iff
#print axioms pratt_exact_word_cut
end Pratt
