import Suite.RankV10ExteriorCoordinateDimension

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2100000

/-- Ordered off-diagonal pairs are precisely two copies of strict
upper pairs, related by swapping entries. -/
noncomputable def upperPairSumEquivOffDiag
    {I : Type*} [LinearOrder I] : (UpperPair I ⊕ UpperPair I) ≃ {p : I × I // p.1 ≠ p.2} where
  toFun
    | Sum.inl p => ⟨p.1,p.2.ne⟩
    | Sum.inr p => ⟨p.1.swap,Ne.symm p.2.ne⟩
  invFun q := if h : q.1.1<q.1.2 then Sum.inl ⟨q.1,h⟩ else
    Sum.inr ⟨q.1.swap,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm q.2)⟩
  left_inv q := by
    rcases q with q|q
    · change (if h : q.1.1<q.1.2 then _ else _) = _
      simp [q.2]
    · have hn : ¬q.1.2<q.1.1 := not_lt_of_ge q.2.le
      change (if h : q.1.2<q.1.1 then _ else _) = _
      simp [hn,Prod.swap_swap]
  right_inv q := by
    obtain ⟨⟨a,b⟩,hne⟩ := q
    by_cases h : a<b <;> simp [h,Prod.swap_swap]

/-- A symmetric sum with zero diagonal has twice the strict
upper-pair sum. -/
theorem sum_symmetric_zero_diag_eq_twice_upper_pair
    {I : Type*} [Fintype I] [LinearOrder I]
    (f : I × I → ℂ) (hsym : ∀ p, f p.swap = f p) (hzero : ∀ i, f (i,i)=0) :
    (∑ p : I × I, f p) = 2 * ∑ p : UpperPair I, f p.1 := by
  classical
  let o := {p : I × I // p.1 ≠ p.2}
  let e : UpperPair I ⊕ UpperPair I ≃ o := upperPairSumEquivOffDiag
  have he := Fintype.sum_equiv e (fun p => f ((e p).1)) (fun p : o => f p.1) (fun _ => rfl)
  have hh := he
  rw [Fintype.sum_sum_type] at hh
  have hpair : (∑ p : o, f p.1) = 2*(∑ p : UpperPair I, f p.1) := by
    have H (p : UpperPair I) : f ((e (Sum.inr p)).1) = f p.1 := hsym p.1
    simp only [show ∀ p : UpperPair I, f ((e (Sum.inl p)).1) = f p.1 from fun _ => rfl,H] at hh
    rw [← hh,two_mul]
  have hz : (∑ p : {q : I × I // ¬q.1 ≠ q.2}, f p.1) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨⟨a,b⟩,hp⟩ := p
    change ¬a ≠ b at hp
    obtain rfl := not_ne_iff.mp hp
    exact hzero a
  have H := Fintype.sum_subtype_add_sum_subtype (fun p : I × I => p.1 ≠ p.2) f
  rw [hz,add_zero] at H
  exact H.symm.trans hpair

#print axioms sum_symmetric_zero_diag_eq_twice_upper_pair
end PPTRank
