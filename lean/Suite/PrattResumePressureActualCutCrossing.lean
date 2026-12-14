import Suite.PrattResumePressureExactHeightWords

namespace Pratt

private theorem readPratt_ge_start (q : ℕ) (w : List ℕ)
    (hw : ∀ m∈w,0<m) : q≤readPrimePath q w := by
  induction w generalizing q with
  | nil => rfl
  | cons m w ih =>
    have hp : 1≤m := hw m List.mem_cons_self
    have E := Nat.mul_le_mul_right q hp
    rw [one_mul] at E
    have E' : q≤m*q+1 := E.trans (Nat.le_succ _)
    exact E'.trans <| ih (m*q+1) (fun j hj=>hw j (List.mem_cons_of_mem _ hj))

theorem pratt_read_prefix_monotone {q : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 q w) : Monotone (fun i : ℕ=>readPrimePath q (w.take i)) := by
  intro i j hij
  have e : i+(j-i)=j := Nat.add_sub_of_le hij
  change readPrimePath q (w.take i)≤readPrimePath q (w.take j)
  rw [←e,List.take_add,readPrimePath_append]
  exact readPratt_ge_start _ _ (fun m hm=>W.1 m (List.mem_of_mem_drop (List.mem_of_mem_take hm)))

/-- There is a unique actual last-low vertex before the first crossing.
The endpoints are literal successive values of the same prime word. -/
theorem pratt_actual_cut_crossing {q Y : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 q w) (hlo : q<Y) (hhi : Y≤readPrimePath q w) :
    ∃! j, j<w.length ∧ readPrimePath q (w.take j)<Y ∧
       Y≤readPrimePath q (w.take (j+1)) := by
  let P := fun i : ℕ => i≤w.length ∧ Y≤readPrimePath q (w.take i)
  have e : ∃ i,P i := ⟨w.length,le_rfl,by simpa using hhi⟩
  let i := Nat.find e
  have hi : P i := Nat.find_spec e
  have ip : i≠0 := by
    intro i0
    have H := hi.2
    rw [i0] at H
    exact (not_le_of_gt hlo) H
  let j := i-1
  have ji : j+1=i := by dsimp [j]; omega
  have jl : j<w.length := by omega
  have hjlo : readPrimePath q (w.take j)<Y := by
    by_contra! J
    have hPl : P j := ⟨jl.le,J⟩
    have K : i≤j := Nat.find_min' e hPl
    omega
  have hjhi : Y≤readPrimePath q (w.take (j+1)) := ji ▸ hi.2
  refine ⟨j,⟨jl,hjlo,hjhi⟩,?_⟩
  intro z hz
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro E
    have m := pratt_read_prefix_monotone W (Nat.succ_le_of_lt E)
    exact (not_le_of_gt hz.2.1) (hjhi.trans m)
  · apply Nat.le_of_not_gt
    intro E
    have m := pratt_read_prefix_monotone W (Nat.succ_le_of_lt E)
    exact (not_le_of_gt hjlo) (hz.2.2.trans m)

theorem pratt_actual_cut_crossing_seed_height {q Y : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 q w) (hlo : q<Y) (hhi : Y≤readPrimePath q w) :
    ∃ j, j<w.length ∧
      let r := readPrimePath q (w.take j)
      r<Y ∧ j≤height r ∧ (Y≤readPrimePath q (w.take (j+1))) ∧
      cutoffPrimeWord 2 r (w.drop j) ∧ readPrimePath r (w.drop j)=readPrimePath q w := by
  obtain ⟨j,⟨hj,hl,hh⟩,_⟩ := pratt_actual_cut_crossing W hlo hhi
  obtain ⟨_,hW,hE,hH⟩ := pratt_exact_word_cut W j hj.le
  exact ⟨j,hj,hl,hH,hh,hW,hE⟩

#print axioms pratt_actual_cut_crossing
#print axioms pratt_actual_cut_crossing_seed_height
end Pratt
