import Suite.PrattTruncation
import Suite.PrattResumeActualRouteWords

namespace Pratt
set_option maxHeartbeats 2450000

/-- The finite words used in the analytic path estimates are exactly
the forward prime multiplier paths above the cutoff. -/
def cutoffPrimeWord (Y q : ℕ) (w : List ℕ) : Prop :=
  (∀ m∈w,0<m) ∧ ∀ j≤w.length,
    Y≤readPrimePath q (w.take j) ∧ (readPrimePath q (w.take j)).Prime

theorem cutoff_word_height_increase (Y q : ℕ) (w : List ℕ) (h : cutoffPrimeWord Y q w) :
    cutoffHeight Y q+w.length≤cutoffHeight Y (readPrimePath q w) := by
  induction w generalizing q with
  | nil => simp [readPrimePath]
  | cons m w ih =>
    let r := m*q+1
    have hq : q.Prime := by simpa [readPrimePath] using (h.2 0 (by omega)).2
    have hr : r.Prime := by simpa [r,readPrimePath] using (h.2 1 (by simp)).2
    have hYq : Y≤q := by simpa [readPrimePath] using (h.2 0 (by omega)).1
    have hm : 0<m := h.1 m List.mem_cons_self
    have hr2 : 2<r := by
      have H := Nat.mul_le_mul_right q (show 1≤m by omega)
      have HQ := hq.two_le
      unfold r
      simp only [Nat.one_mul] at H
      omega
    have hChild : q∈children r := by
      unfold children
      apply Nat.mem_primeFactors.mpr
      refine ⟨hq,?_,by omega⟩
      use m
      unfold r
      rw [Nat.add_sub_cancel,Nat.mul_comm]
    have hW : cutoffPrimeWord Y r w := by
      refine ⟨fun k hk=>h.1 k (List.mem_cons_of_mem _ hk),?_⟩
      intro j hj
      have H := h.2 (j+1) (by simpa only [List.length_cons] using Nat.succ_le_succ hj)
      exact H
    have H := ih r hW
    have HS := cutoffHeight_le_of_child (Y:=Y) hr2 hChild hYq
    change cutoffHeight Y q+(w.length+1)≤cutoffHeight Y (readPrimePath r w)
    omega

theorem cutoff_height_has_actual_word (Y p : ℕ) (hp : p.Prime) (hY : Y≤p) :
    ∃ q : ℕ,∃ w : List ℕ,cutoffPrimeWord Y q w ∧ readPrimePath q w=p ∧ w.length=cutoffHeight Y p := by
  classical
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hz : cutoffHeight Y p=0
    · refine ⟨p,[],?_,rfl,by simpa using hz.symm⟩
      refine ⟨by simp,?_⟩
      intro j _
      simpa [readPrimePath] using And.intro hY hp
    · have hp2 : 2<p := by
        by_contra! H
        exact hz (by rw [cutoffHeight,if_pos (Or.inl H)])
      let S := ((children p).filter (fun q=>Y≤q)).attach
      let f (a : {q // q∈(children p).filter (fun r=>Y≤r)}) := cutoffHeight Y a.val+1
      have HSup : cutoffHeight Y p=S.sup f := by
        conv_lhs => rw [cutoffHeight,if_neg (by omega)]
      have hS : S.Nonempty := by
        by_contra H
        have hs := Finset.not_nonempty_iff_eq_empty.mp H
        rw [HSup,hs,Finset.sup_empty] at hz
        exact hz rfl
      obtain ⟨a,ha,hMax⟩ := Finset.exists_mem_eq_sup S hS f
      have hChild := (Finset.mem_filter.mp a.property).1
      have hYA := (Finset.mem_filter.mp a.property).2
      obtain ⟨q,w,hW,hEnd,hLen⟩ := ih a.val (child_lt hChild) (child_prime hChild) hYA
      obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hChild
      have hM : 0<m := by
        by_contra! H
        have hm0 : m=0 := by omega
        simp [hm0] at hm
        omega
      have hpm : m*a.val+1=p := by
        rw [Nat.mul_comm,← hm]
        omega
      refine ⟨q,w++[m],?_,?_,?_⟩
      · constructor
        · intro b hb
          rcases List.mem_append.mp hb with h|h
          · exact hW.1 b h
          · have H := List.mem_singleton.mp h
            exact H ▸ hM
        · intro j hj
          by_cases H : j≤w.length
          · rw [List.take_append_of_le_length H]
            exact hW.2 j H
          · have hj' : j=(w++[m]).length := by
              simp only [List.length_append,List.length_singleton] at hj ⊢
              omega
            rw [hj',List.take_length,readPrimePath_append,hEnd]
            change Y≤m*a.val+1 ∧ (m*a.val+1).Prime
            rw [hpm]
            exact ⟨hY,hp⟩
      · rw [readPrimePath_append,hEnd]
        exact hpm
      · rw [HSup,hMax]
        simp only [List.length_append,List.length_singleton,hLen,f]

theorem cutoff_height_ge_iff_actual_word (Y p J : ℕ) (hp : p.Prime) (hY : Y≤p) :
    J≤cutoffHeight Y p ↔
      ∃ q : ℕ,∃ w : List ℕ,cutoffPrimeWord Y q w ∧ readPrimePath q w=p ∧ J≤w.length := by
  constructor
  · intro h
    obtain ⟨q,w,hWord,hP,hW⟩ := cutoff_height_has_actual_word Y p hp hY
    exact ⟨q,w,hWord,hP,hW ▸ h⟩
  · rintro ⟨q,w,hW,hP,hLen⟩
    have H := cutoff_word_height_increase Y q w hW
    rw [hP] at H
    omega

#print axioms cutoff_height_ge_iff_actual_word
end Pratt
