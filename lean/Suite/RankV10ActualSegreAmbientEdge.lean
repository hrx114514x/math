import Suite.RankV10ActualLaurentGridValidity
namespace PPTRank
open scoped BigOperators

/-- Same ambient Laurent section on every actual product coordinate
chart, placed in the terminal Koszul wedge. -/
noncomputable def segreAmbientLaurentEdge {I J K R : Type*}
    [Fintype K] [CommRing R] (f : SegreLaurentRing I J R) : SegreLaurentTotalGrid I J K R := by
  classical
  exact fun k s t => if k=Finset.univ ∧ s.card=1 ∧ t.card=1 then f else 0

private theorem cech_chart_constant_is_cycle
    {I R : Type*} [LinearOrder I] [CommRing R] (a : R) (s : Finset I) :
    cechIncidenceDifferential (fun t => if t.card=1 then a else 0) s=0 := by
  classical
  by_cases hs : s.card=2
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hs
    unfold cechIncidenceDifferential
    have hxy' : x∉({y}:Finset I) := by simp [hxy]
    have hErase : ({y}:Finset I).erase x={y} := Finset.erase_eq_of_not_mem hxy'
    rw [show ({x,y}:Finset I)=insert x {y} from rfl,Finset.sum_insert hxy']
    simp only [Finset.erase_insert hxy',Finset.card_singleton,if_true,Finset.sum_singleton,
      Finset.erase_insert_of_ne hxy,Finset.erase_singleton,Finset.insert_empty,hErase]
    rcases lt_or_gt_of_ne hxy with h|h
    · have hx : cechPrecedingCount ({x,y}:Finset I) x=0 := by
        simp [cechPrecedingCount,Finset.filter_insert,not_lt_of_ge h.le,Finset.filter_singleton]
      have hy : cechPrecedingCount ({x,y}:Finset I) y=1 := by
        simp [cechPrecedingCount,Finset.filter_insert,h,Finset.filter_singleton]
      rw [hx,hy]
      simp
    · have hx : cechPrecedingCount ({x,y}:Finset I) x=1 := by
        simp [cechPrecedingCount,Finset.filter_insert,h,Finset.filter_singleton]
      have hy : cechPrecedingCount ({x,y}:Finset I) y=0 := by
        simp [cechPrecedingCount,Finset.filter_insert,not_lt_of_ge h.le,Finset.filter_singleton]
      rw [hx,hy]
      simp
  · unfold cechIncidenceDifferential
    apply Finset.sum_eq_zero
    intro i hi
    have H := Finset.card_erase_add_one hi
    have h : (s.erase i).card≠1 := by omega
    simp [h]

/-- The ambient edge is an actual total cocycle, not merely a formal
associated-graded class. -/
theorem segre_ambient_laurent_edge_actual_cycle
    {I J K R : Type*} [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→SegreLaurentRing I J R) (f : SegreLaurentRing I J R) :
    segreCechKoszulTotalDifferential w (segreAmbientLaurentEdge (K:=K) f)=0 := by
  classical
  funext k s t
  unfold segreCechKoszulTotalDifferential segreKoszulHorizontal segreKoszulVertical
    productCechDifferential weightedKoszulDifferential
  have h₁ : cechIncidenceDifferential (fun u => segreAmbientLaurentEdge f k u t) s=0 := by
    by_cases h : k=Finset.univ ∧ t.card=1
    · have H (u : Finset I) : segreAmbientLaurentEdge f k u t=(if u.card=1 then f else 0) := by
        simp [segreAmbientLaurentEdge,h.1,h.2]
      simp_rw [H]
      exact cech_chart_constant_is_cycle f s
    · have H (u : Finset I) : segreAmbientLaurentEdge f k u t=0 := by
        apply if_neg
        rintro ⟨h₁,_,h₂⟩
        exact h ⟨h₁,h₂⟩
      simp [cechIncidenceDifferential,H]
  have h₂ : cechIncidenceDifferential (segreAmbientLaurentEdge f k s) t=0 := by
    by_cases h : k=Finset.univ ∧ s.card=1
    · have H : segreAmbientLaurentEdge f k s=fun u => if u.card=1 then f else 0 := by
        funext u
        simp [segreAmbientLaurentEdge,h.1,h.2]
      rw [H]
      exact cech_chart_constant_is_cycle f t
    · have H (u : Finset J) : segreAmbientLaurentEdge f k s u=0 := by
        apply if_neg
        rintro ⟨h₁,h₂,_⟩
        exact h ⟨h₁,h₂⟩
      simp [cechIncidenceDifferential,H]
  have h₃ : (∑ i∈k,(-1:SegreLaurentRing I J R)^(cechPrecedingCount k i)*w i*
      segreAmbientLaurentEdge f (k.erase i) s t)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have H : k.erase i≠Finset.univ := fun h =>
      (Finset.not_mem_erase i k) (h.symm ▸ Finset.mem_univ _)
    simp [segreAmbientLaurentEdge,H]
  simp only [h₁,h₂,h₃,mul_zero,add_zero]
  rfl

theorem segre_ambient_laurent_edge_valid
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [CommRing R]
    (τ : ℤ) (f : SegreLaurentRing I J R)
    (hf : ∀ a∈f.support,(∀ j,0≤a.1 j) ∧ (∀ j,0≤a.2 j) ∧ (∑ j,a.1 j)=τ ∧ (∑ j,a.2 j)=0) :
    ValidSegreLaurentTotalGrid (K:=K) τ 0 (segreAmbientLaurentEdge f) := by
  classical
  constructor
  · intro k s t
    unfold segreAmbientLaurentEdge
    split_ifs with H
    · rw [H.1,Finset.card_univ]
      simp only [sub_self,add_zero]
      intro a ha
      obtain ⟨hA,hB,hP,hQ⟩ := hf a ha
      refine ⟨⟨?_,?_,Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega)⟩,hP,hQ⟩
      · intro i hi
        have H' : a.1 i<0 := by simpa [cechLaurentNegativeSupport] using hi
        exact False.elim ((not_lt_of_ge (hA i)) H')
      · intro i hi
        have H' : a.2 i<0 := by simpa [cechLaurentNegativeSupport] using hi
        exact False.elim ((not_lt_of_ge (hB i)) H')
    · exact segre_laurent_cell_zero _ _ _ _
  · intro k s t h
    unfold segreAmbientLaurentEdge
    apply if_neg
    rintro ⟨hk,hs,ht⟩
    exact h (by rw [hk,Finset.card_univ,hs,ht]; ring)

theorem segre_ambient_laurent_edge_eq_zero_only_if_section_zero
    {I J K R : Type*} [Fintype K] [Nonempty I] [Nonempty J] [CommRing R]
    (f : SegreLaurentRing I J R) (hf : segreAmbientLaurentEdge (K:=K) f=0) : f=0 := by
  classical
  let i : I := Classical.choice inferInstance
  let j : J := Classical.choice inferInstance
  have H := congrFun (congrFun (congrFun hf Finset.univ) ({i}:Finset I)) ({j}:Finset J)
  simpa [segreAmbientLaurentEdge] using H

#print axioms segre_ambient_laurent_edge_actual_cycle
#print axioms segre_ambient_laurent_edge_valid
#print axioms segre_ambient_laurent_edge_eq_zero_only_if_section_zero
end PPTRank
