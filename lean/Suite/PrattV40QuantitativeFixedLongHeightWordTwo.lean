import Suite.PrattResumePressureExactHeightWords

namespace QuantitativePratt
open Classical

theorem source_height_word_from_two (p : ℕ) (hp : p.Prime) :
    ∃ w : List ℕ,Pratt.cutoffPrimeWord 2 2 w ∧ Pratt.readPrimePath 2 w=p ∧
      w.length=Pratt.height p := by
  obtain ⟨q,w,hW,he,hl⟩:= (Pratt.pratt_exact_height_word_iff p (Pratt.height p) hp).mp le_rfl
  by_cases hq : q=2
  · exact ⟨w,hq ▸ hW,hq ▸ he,hl⟩
  · have hq' : q.Prime := (hW.2 0 (by simp)).2
    obtain ⟨m,hm⟩:=hq'.odd_of_ne_two hq
    have HM : m*2+1=q := by omega
    have ht := hq'.two_le
    have hm0 : 0<m := by omega
    have H : Pratt.cutoffPrimeWord 2 2 (m::w) := by
      refine ⟨?_,?_⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl|hn
        · exact hm0
        · exact hW.1 n hn
      · intro i hi
        cases i with
        | zero => simp [Pratt.readPrimePath,Nat.prime_two]
        | succ i =>
          change 2≤Pratt.readPrimePath (m*2+1) (w.take i) ∧
            (Pratt.readPrimePath (m*2+1) (w.take i)).Prime
          rw [HM]
          exact hW.2 i (by simpa using hi)
    have hEnd : Pratt.readPrimePath 2 (m::w)=p := by
      change Pratt.readPrimePath (m*2+1) w=p
      rwa [HM]
    have hFalse := (Pratt.pratt_exact_height_word_iff p (w.length+1) hp).mpr ⟨2,m::w,H,hEnd,rfl⟩
    omega

#print axioms source_height_word_from_two
end QuantitativePratt
