import Suite.PrattResumePressureSparseHighSquares

namespace Pratt

/-- From actual divisibility in a Carmichael iterate, extract an
actual high predecessor word. The three path exclusions are stated
on genuine paths ending at a factor of n, rather than as a guessed
bound on a surrogate path length. -/
theorem pratt_sparse_actual_high_witness
    (n k q Y L E C F : ℕ) (hn : 0<n) (hq : q.Prime)
    (hK : L+E+F<k) (hD : q∣(groupCarmichael^[k]) n)
    (hLow : ∀ w,cutoffPrimeWord 2 q w → readPrimePath q w∣n →
      ∀ j≤w.length, readPrimePath q (w.take j)<Y →
        j≤L ∧ carWordExcess q (w.take j)≤E)
    (hCross : ∀ u m v, cutoffPrimeWord 2 q (u++m::v) →
      readPrimePath q (u++m::v)∣n → readPrimePath q u<Y →
      Y≤m*readPrimePath q u+1 → m.factorization (readPrimePath q u)≤C)
    (hHigh : ∀ r v,cutoffPrimeWord 2 r v → Y≤r → readPrimePath r v∣n →
      carWordSquareFreeEdges r v)
    (hTerminal : ∀ w, cutoffPrimeWord 2 q w → readPrimePath q w∣n →
      n.factorization (readPrimePath q w)≤F) :
    ∃ r v, Y≤r ∧ cutoffPrimeWord 2 r v ∧ readPrimePath r v∣n ∧
      k≤v.length+L+E+C+F := by
  obtain ⟨w,W,elapsed,wd⟩:=car_iterate_elapsed_word n k q hn hq hD
  have term := hTerminal w W wd
  by_cases hqY : Y≤q
  · have e0 := carWordExcess_eq_zero_of_squareFree q w W (hHigh q w W hqY wd)
    rw [carWordExcess_budget n q w W,e0,add_zero] at elapsed
    exact ⟨q,w,hqY,W,wd,by omega⟩
  have highEnd : Y≤readPrimePath q w := by
    by_contra! H
    obtain ⟨lo,ex⟩:=hLow w W wd w.length le_rfl (by simpa using H)
    rw [List.take_length] at ex
    rw [carWordExcess_budget n q w W] at elapsed
    omega
  obtain ⟨j,⟨hj0,hj1,hj2⟩,_⟩ := pratt_actual_cut_crossing W (lt_of_not_ge hqY) highEnd
  let u := w.take j
  have uL : u.length=j := List.length_take_of_le hj0.le
  have hnDrop : w.drop j≠[] := by
    intro E
    have t : (w.drop j).length=0 := by rw [E]; rfl
    rw [List.length_drop] at t
    omega
  obtain ⟨m,v,e⟩ := List.exists_cons_of_ne_nil hnDrop
  have eqw : u++m::v=w := by
    rw [←e]
    exact List.take_append_drop _ _
  let r := m*readPrimePath q u+1
  have hR : Y≤r := by
    rw [List.take_add,readPrimePath_append,e] at hj2
    exact hj2
  have vw : cutoffPrimeWord 2 r v := by
    have H := cutoffPrimeWord_suffix W (j+1) (by omega)
    have hd : w.drop (j+1)=v := by
      rw [←List.drop_drop,e]
      rfl
    rw [hd,List.take_add,e,readPrimePath_append] at H
    exact H
  have vD : readPrimePath r v∣n := by
    rw [←eqw,readPrimePath_append] at wd
    exact wd
  obtain ⟨lo,ex⟩:=hLow w W wd j hj0.le hj1
  have W' : cutoffPrimeWord 2 q (u++m::v) := eqw ▸ W
  have d' : readPrimePath q (u++m::v)∣n := eqw ▸ wd
  have elapsed' : k≤carElapsedWordBudget n q (u++m::v)-1 := eqw ▸ elapsed
  have cross := hCross u m v W' d' hj1 hR
  have H := car_elapsed_high_section_of_cut n q k m u v W' elapsed' (hHigh r v vw hR vD)
  have term' := hTerminal (u++m::v) W' d'
  change carWordExcess q u≤E at ex
  exact ⟨r,v,hR,vw,vD,by omega⟩

#print axioms pratt_sparse_actual_high_witness
end Pratt
