import Suite.PrattResumeCarmichaelTopReduction
import Suite.PrattResumeCutoffWordExact

namespace Pratt
set_option maxHeartbeats 1000000

theorem cutoff_descendant_has_actual_word {Y p q : ℕ} (hp : p.Prime) (hY : Y≤p)
    (h : Relation.ReflTransGen (cutoffHighChild Y) p q) :
    ∃ w : List ℕ,cutoffPrimeWord Y q w ∧ readPrimePath q w=p := by
  induction h with
  | refl =>
    refine ⟨[],⟨by simp,?_⟩,rfl⟩
    intro j _
    simpa [readPrimePath] using And.intro hY hp
  | @tail a b hab edge ih =>
    obtain ⟨w,hw,hP⟩ := ih
    obtain ⟨hbY,hb⟩ := edge
    obtain ⟨m,hM⟩ := Nat.dvd_of_mem_primeFactors hb
    have hMpos : 0<m := by
      by_contra! H
      have hh : m=0 := by omega
      simp [hh] at hM
      have hB := child_lt hb
      have hB2 := (child_prime hb).two_le
      omega
    have hA : m*b+1=a := by
      rw [Nat.mul_comm,←hM]
      have := child_lt hb
      omega
    refine ⟨m::w,⟨?_,?_⟩,?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact hMpos
      · exact hw.1 n hn
    · intro j hj
      cases j with
      | zero => simpa [readPrimePath] using And.intro hbY (child_prime hb)
      | succ j =>
          have hj' : j≤w.length := by simpa using hj
          change Y≤readPrimePath (m*b+1) (w.take j) ∧ (readPrimePath (m*b+1) (w.take j)).Prime
          rw [hA]
          exact hw.2 j hj'
    · change readPrimePath (m*b+1) w=p
      rwa [hA]

theorem cutoff_actual_word_has_descendant {Y q : ℕ} (w : List ℕ)
    (h : cutoffPrimeWord Y q w) :
    Relation.ReflTransGen (cutoffHighChild Y) (readPrimePath q w) q := by
  induction w generalizing q with
  | nil => exact Relation.ReflTransGen.refl
  | cons m w ih =>
    let r := m*q+1
    have hq := h.2 0 (by simp)
    have hqp : q.Prime := by simpa [readPrimePath] using hq.2
    have hm : 0<m := h.1 m List.mem_cons_self
    have hqY : Y≤q := by simpa [readPrimePath] using hq.1
    have hb : q∈children r := by
      unfold children
      apply Nat.mem_primeFactors.mpr
      have hpos : 0<m*q := Nat.mul_pos hm hqp.pos
      refine ⟨hqp,?_,by simpa [r] using hpos.ne'⟩
      use m
      simp [r,Nat.mul_comm]
    have hs : cutoffPrimeWord Y r w := by
      refine ⟨fun a ha=>h.1 a (List.mem_cons_of_mem _ ha),?_⟩
      intro j hj
      exact h.2 (j+1) (by simpa using hj)
    exact (ih hs).tail ⟨hqY,hb⟩

theorem cutoff_descendant_iff_actual_word {Y p q : ℕ}
    (hp : p.Prime) (hY : Y≤p) :
    Relation.ReflTransGen (cutoffHighChild Y) p q ↔
      ∃ w : List ℕ,cutoffPrimeWord Y q w ∧ readPrimePath q w=p := by
  constructor
  · exact cutoff_descendant_has_actual_word hp hY
  · rintro ⟨w,hw,rfl⟩
    exact cutoff_actual_word_has_descendant w hw

#print axioms cutoff_descendant_iff_actual_word
end Pratt
