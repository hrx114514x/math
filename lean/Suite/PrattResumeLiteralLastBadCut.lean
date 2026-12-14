import Suite.PrattResumeActualBlockDecompose

namespace Pratt
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

theorem pratt_literal_last_bad_cut (G : ℕ→Prop) (q : ℕ) (w : List ℕ)
    (hM : ∀ m∈w,2≤m) :
    prattGoodPath G q w ∨ ¬G (readPrimePath q w) ∨
      ∃ i < w.length, ∃ m : ℕ, ∃ v : List ℕ,
        2≤m ∧ ¬G (readPrimePath q (w.take i)) ∧
        prattGoodPath G (m*readPrimePath q (w.take i)+1) v ∧
        w=w.take i ++ m::v := by
  classical
  by_cases hAll : ∀ i ≤ w.length,G (readPrimePath q (w.take i))
  · exact Or.inl ⟨hM,hAll⟩
  by_cases hTop : G (readPrimePath q w)
  · push_neg at hAll
    obtain ⟨i,hi,hBad⟩:=hAll
    let E := (Finset.range (w.length+1)).filter (fun j=>¬G (readPrimePath q (w.take j)))
    have hE : E.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hBad⟩⟩
    let j := E.max' hE
    have hj := Finset.max'_mem E hE
    obtain ⟨hr,hjB⟩:=Finset.mem_filter.mp hj
    have hj' : j<w.length := by
      have hl : j≤w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      apply lt_of_le_of_ne hl
      intro H
      change ¬G (readPrimePath q (w.take j)) at hjB
      apply hjB
      rwa [H,List.take_length]
    let m := w[j]
    let v := w.drop (j+1)
    have Htake : w.take (j+1)=w.take j++[m] := (List.take_append_getElem (l:=w) hj').symm
    have hEq : w=w.take j++m::v := by
      have HE := List.take_append_drop (j+1) w
      rw [Htake,List.append_assoc] at HE
      exact HE.symm
    refine Or.inr (Or.inr ⟨j,hj',m,v,hM m (List.getElem_mem _),hjB,?_,hEq⟩)
    refine ⟨fun a ha=>hM a (List.mem_of_mem_drop ha),fun n hn=>?_⟩
    have hLen : n+(j+1)≤w.length := by unfold v at hn; rw [List.length_drop] at hn; omega
    have Hgood : G (readPrimePath q (w.take (j+1+n))) := by
      by_contra Hbad'
      have Hmem : j+1+n∈E := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)),Hbad'⟩
      have HH := Finset.le_max' E _ Hmem
      have HH' : j+1+n≤j := HH
      omega
    have Hcut : w.take (j+1+n)=w.take j++m::v.take n := by
      have HA : (w.take j).length=j := by rw [List.length_take,Nat.min_eq_left hj'.le]
      conv_lhs => arg 2; rw [hEq]
      rw [List.take_append_eq_append_take,List.take_of_length_le (by rw [HA]; omega),HA,
        show j+1+n-j = n+1 by omega,List.take_succ_cons]
    rwa [Hcut,readPrimePath_append,readPrimePath] at Hgood
  · exact Or.inr (Or.inl hTop)

#print axioms pratt_literal_last_bad_cut
end
end Pratt
