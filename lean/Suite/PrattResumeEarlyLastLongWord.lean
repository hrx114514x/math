import Suite.PrattResumeEarlyShortRun
import Suite.PrattResumeEarlyWords

namespace Pratt
noncomputable section

/-- A forward word carrying the actual multiplier of each prime
link, rather than just an abstract reachability path. -/
inductive PrattEarlyActualWord : ℕ → ℕ → List ℕ → Prop where
  | empty (q : ℕ) : PrattEarlyActualWord q q []
  | cons {q p m : ℕ} {w : List ℕ} :
      q.Prime → (m*q+1).Prime → 0<m →
      PrattEarlyActualWord (m*q+1) p w → PrattEarlyActualWord q p (m::w)

inductive PrattEarlyShortWord : ℕ → ℕ → List ℕ → Prop where
  | empty (q : ℕ) : PrattEarlyShortWord q q []
  | cons {q p m : ℕ} {w : List ℕ} :
      q.Prime → (m*q+1).Prime → 0<m →
      Real.log (m:ℝ)<(Real.log (q:ℝ))^((3:ℝ)/4) →
      PrattEarlyShortWord (m*q+1) p w → PrattEarlyShortWord q p (m::w)

theorem pratt_early_short_word_yields_run {q p : ℕ} {w : List ℕ}
    (h : PrattEarlyShortWord q p w) : PrattEarlyShortRun q p w.length := by
  induction h with
  | empty q => exact PrattEarlyShortRun.empty q
  | @cons q p m w hq hr hm hshort hTail ih =>
    exact PrattEarlyShortRun.step ⟨hq,hr,m,hm,rfl,hshort⟩ ih

theorem pratt_early_actual_word_yields_chain {q p : ℕ} {w : List ℕ}
    (h : PrattEarlyActualWord q p w) : PrimeChain q p w.length := by
  induction h with
  | empty q => exact PrimeChain.empty q
  | @cons q p m w hq hr hm hTail ih =>
    have D : q∣m*q+1-1 := by rw [Nat.add_sub_cancel]; exact dvd_mul_left q m
    have Q : q∈(m*q+1-1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq,D,by have := hr.two_le; omega⟩
    exact PrimeChain.descend Q ih

/-- Exact classified last-long decomposition used in the source
negative-series argument. The multiplier, start label and suffix
are actual adjacent labels and actual retained-direction words. -/
theorem pratt_early_word_last_long {q p : ℕ} {w : List ℕ}
    (h : PrattEarlyActualWord q p w) :
    PrattEarlyShortWord q p w ∨
      ∃ r m pre tail, w=pre++m::tail ∧
        PrattEarlyActualWord q r pre ∧
        r.Prime ∧ (m*r+1).Prime ∧ 0<m ∧
        (Real.log (r:ℝ))^((3:ℝ)/4)≤Real.log (m:ℝ) ∧
        PrattEarlyShortWord (m*r+1) p tail := by
  induction h with
  | empty q => exact Or.inl (PrattEarlyShortWord.empty q)
  | @cons q p m w hq hr hm hTail ih =>
    rcases ih with short | ⟨r,l,pre,tail,ew,hpre,rP,lP,hl,hlong,hpost⟩
    · by_cases h : Real.log (m:ℝ)<(Real.log (q:ℝ))^((3:ℝ)/4)
      · exact Or.inl (PrattEarlyShortWord.cons hq hr hm h short)
      · exact Or.inr ⟨q,m,[],w,rfl,PrattEarlyActualWord.empty q,hq,hr,hm,le_of_not_gt h,short⟩
    · exact Or.inr ⟨r,l,m::pre,tail,by simp only [ew,List.cons_append],
        PrattEarlyActualWord.cons hq hr hm hpre,rP,lP,hl,hlong,hpost⟩

theorem pratt_early_actual_word_reward_split {q p : ℕ} {w : List ℕ}
    (h : PrattEarlyActualWord q p w) (z : ℝ) :
    PrattEarlyShortRun q p w.length ∨
      ∃ r m pre tail, w=pre++m::tail ∧ PrattEarlyActualWord q r pre ∧
        r.Prime ∧ (m*r+1).Prime ∧ 0<m ∧
        (Real.log (r:ℝ))^((3:ℝ)/4)≤Real.log (m:ℝ) ∧
        PrattEarlyShortRun (m*r+1) p tail.length ∧
        z^w.length=z^pre.length*z*z^tail.length := by
  rcases pratt_early_word_last_long h with h|⟨r,m,pre,tail,E,hp,hr,hR,hm,ht,hs⟩
  · exact Or.inl (pratt_early_short_word_yields_run h)
  · refine Or.inr ⟨r,m,pre,tail,E,hp,hr,hR,hm,ht,pratt_early_short_word_yields_run hs,?_⟩
    rw [E,List.length_append,List.length_cons,pow_add,pow_succ]
    ring

#print axioms pratt_early_word_last_long
#print axioms pratt_early_actual_word_reward_split
end
end Pratt
