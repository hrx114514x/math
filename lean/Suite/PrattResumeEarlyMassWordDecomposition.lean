import Suite.PrattResumeEarlyLastLongWord
import Suite.PrattResumeIteratesSeedChoiceSuccess

namespace Pratt
noncomputable section

private theorem pratt_early_chain_root {q p j : ℕ}
    (h : PrimeChain q p j) (hp : p.Prime) : q.Prime := by
  cases h with
  | empty => exact hp
  | descend h _ => exact Nat.prime_of_mem_primeFactors h

/-- Every actual enumerated backward label word yields its directed
chain, with exact distance and no dummy label. -/
theorem pratt_early_chain_from_finite_words (k p : ℕ) (w : List ℕ)
    (hW : w∈prattEarlyChainWords k p) :
    PrimeChain ((w.getLast?).getD p) p w.length := by
  induction k generalizing p w with
  | zero =>
    have E : w=[] := by simpa [prattEarlyChainWords] using hW
    subst w
    exact PrimeChain.empty p
  | succ k ih =>
    change w∈insert [] ((p-1).primeFactors.biUnion
      (fun q=>(prattEarlyChainWords k q).image (List.cons q))) at hW
    rcases Finset.mem_insert.mp hW with E|H
    · subst w
      exact PrimeChain.empty p
    · obtain ⟨q,hq,W⟩ := Finset.mem_biUnion.mp H
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp W
      have C := pratt_seed_chain_append_top (ih q v hv) hq
      cases v with
      | nil => exact C
      | cons r v => simpa [List.getLast?_cons, List.getLast?_eq_none_iff] using C

/-- A prime chain in the exact sample has a forward multiplier word
of the same length. Here m is obtained from actual divisibility. -/
theorem pratt_early_actual_word_from_prime_chain {q p j : ℕ} (hp : p.Prime)
    (hC : PrimeChain q p j) :
    ∃ w : List ℕ, w.length=j ∧ PrattEarlyActualWord q p w := by
  induction hC with
  | empty p => exact ⟨[],rfl,PrattEarlyActualWord.empty p⟩
  | @descend q r p j hrp hTail ih =>
    have rp := pratt_early_chain_root hTail hp
    obtain ⟨w,hw,actual⟩:=ih hp
    obtain ⟨qp,div,_⟩:=Nat.mem_primeFactors.mp hrp
    obtain ⟨m,hdiv⟩ := div
    have hm : 0<m := by
      have rr := rp.two_le
      by_contra H
      have z : m=0 := by omega
      simp [z] at hdiv
      omega
    have eq : m*q+1=r := by rw [Nat.mul_comm]; omega
    refine ⟨m::w,by simp [hw],PrattEarlyActualWord.cons qp (eq ▸ rp) hm ?_⟩
    simpa only [eq] using actual

/-- Every weighted object in the exact f_z enumeration admits the
source's last-long split; the weight is preserved exactly. -/
theorem pratt_early_finite_mass_word_actual_decomposition (z : ℝ)
    (p : ℕ) (hp : p.Prime) (w : List ℕ) (hw : w∈prattEarlyChainWords p p) :
    let q := (w.getLast?).getD p
    PrattEarlyShortRun q p w.length ∨
      ∃ (r m : ℕ) (pre tail : List ℕ), pre.length+1+tail.length=w.length ∧
        PrattEarlyActualWord q r pre ∧ r.Prime ∧ (m*r+1).Prime ∧ 0<m ∧
        (Real.log (r:ℝ))^((3:ℝ)/4)≤Real.log (m:ℝ) ∧
        PrattEarlyShortRun (m*r+1) p tail.length ∧
        z^w.length=z^pre.length*z*z^tail.length := by
  dsimp only
  obtain ⟨v,hLen,hActual⟩ := pratt_early_actual_word_from_prime_chain hp
    (pratt_early_chain_from_finite_words p p w hw)
  rcases pratt_early_actual_word_reward_split hActual z with S|⟨r,m,pre,tail,E,A,hr,hR,hm,mLong,S,Q⟩
  · exact Or.inl (by simpa only [hLen] using S)
  · refine Or.inr ⟨r,m,pre,tail,?_,A,hr,hR,hm,mLong,S,by simpa only [hLen] using Q⟩
    rw [E,List.length_append,List.length_cons] at hLen
    omega

#print axioms pratt_early_chain_from_finite_words
#print axioms pratt_early_finite_mass_word_actual_decomposition
end
end Pratt
